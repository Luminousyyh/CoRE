"""Reject proof receipts whose source changes while the kernel audit runs."""

from pathlib import Path
import runpy
import shutil
import subprocess
import json
from unittest.mock import patch

import pytest


VERIFIER = Path(__file__).resolve().parents[1] / "verify.py"


def audit_fixture(tmp_path, *, mutate=False, extra="", nested=False):
    shutil.copy2(VERIFIER, tmp_path / "verify.py")
    (tmp_path / "CoRe").mkdir()
    source = tmp_path / "CoRe" / "Example.lean"
    source.write_text("namespace CoRe.Example\ntheorem checked : True := by trivial\n"
                      + extra + "\nend CoRe.Example\n", encoding="utf-8")
    if nested:
        source.write_text("namespace CoRe\n  namespace Example\n"
                          "    theorem checked : True := by trivial\n"
                          "  end Example\nend CoRe\n", encoding="utf-8")
    for filename in ("CoRe.lean", "lean-toolchain", "lakefile.toml", "lake-manifest.json"):
        (tmp_path / filename).write_text("fixture\n", encoding="utf-8")

    def run(args, **kwargs):
        output = ""
        if args[-1] == "verification/Audit.lean" or args[-1] == "verification\\Audit.lean":
            output = "'CoRe.Example.checked' does not depend on any axioms\n"
            if mutate:
                source.write_text(source.read_text(encoding="utf-8") + "-- changed during audit\n",
                                  encoding="utf-8")
        elif args[-1] == "--version":
            output = "Lean (version 4.33.1)\n"
        return subprocess.CompletedProcess(args, 0, output)

    with patch("subprocess.run", side_effect=run):
        runpy.run_path(str(tmp_path / "verify.py"), run_name="__main__")


def test_changed_source_cannot_receive_a_passing_receipt(tmp_path):
    with pytest.raises(SystemExit, match="changed during"):
        audit_fixture(tmp_path, mutate=True)


def test_indented_unused_project_axiom_is_rejected(tmp_path):
    with pytest.raises(SystemExit, match="axiom declaration"):
        audit_fixture(tmp_path, extra="  axiom hidden : False\n")


def test_unused_private_unfinished_proof_is_rejected(tmp_path):
    with pytest.raises(SystemExit, match="Unfinished proof"):
        audit_fixture(tmp_path, extra="private theorem unfinished : False := by sorry\n")


def test_comments_are_not_mistaken_for_unfinished_proofs(tmp_path):
    audit_fixture(tmp_path, extra="/- Nested /- sorry -/ comment\n  axiom harmlessText : False\n-/\n")


def test_unchanged_checked_source_receives_receipt(tmp_path):
    audit_fixture(tmp_path)
    assert (tmp_path / "verification" / "receipt.json").is_file()


def test_indented_public_theorem_is_included_in_audit(tmp_path):
    audit_fixture(tmp_path, nested=True)
    receipt = json.loads((tmp_path / "verification" / "receipt.json").read_text())
    assert receipt["theorem_count"] == 1
    assert "CoRe.Example.checked" in receipt["theorems"]
    audit = (tmp_path / "verification" / "Audit.lean").read_text()
    assert "#print axioms CoRe.Example.checked" in audit
