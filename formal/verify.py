"""Build the proof library and record the actual axioms of every exported theorem."""

from pathlib import Path
import hashlib
import json
import re
import subprocess

ROOT = Path(__file__).resolve().parent
OUT = ROOT / "verification"
OUT.mkdir(exist_ok=True)


def source_snapshot():
    sources = list((ROOT / "CoRe").glob("*.lean"))
    sources += [ROOT / name for name in (
        "CoRe.lean", "lean-toolchain", "lakefile.toml", "lake-manifest.json", "verify.py")]
    return {str(path.relative_to(ROOT)): hashlib.sha256(path.read_bytes()).hexdigest()
            for path in sorted(sources)}


def code_only(body):
    """Mask strings and Lean's line/nested block comments, preserving newlines."""
    masked = list(body)
    i, depth, quoted = 0, 0, False
    while i < len(body):
        width = 1
        if depth:
            if body.startswith("/-", i):
                depth += 1
                width = 2
            elif body.startswith("-/", i):
                depth -= 1
                width = 2
        elif quoted:
            if body[i] == "\\":
                width = min(2, len(body) - i)
            elif body[i] == '"':
                quoted = False
        elif body.startswith("/-", i):
            depth, width = 1, 2
        elif body.startswith("--", i):
            width = (body.find("\n", i) if "\n" in body[i:] else len(body)) - i
        elif body[i] == '"':
            quoted = True
        else:
            i += 1
            continue
        for j in range(i, i + width):
            if body[j] != "\n":
                masked[j] = " "
        i += width
    return "".join(masked)


def run(args, name):
    result = subprocess.run(args, cwd=ROOT, text=True, encoding="utf-8", errors="replace",
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    (OUT / name).write_text(result.stdout, encoding="utf-8")
    if result.returncode:
        raise SystemExit(f"Command failed ({result.returncode}). See {OUT / name}")
    return result.stdout


initial_hashes = source_snapshot()
run(["lake", "build"], "build.log")
names = []
hashes = {}
for source in sorted((ROOT / "CoRe").glob("*.lean")):
    body = code_only(source.read_text(encoding="utf-8"))
    if re.search(r"\b(?:sorry|admit)\b", body):
        raise SystemExit(f"Unfinished proof in {source.name}")
    if re.search(r"^\s*(?:@\[[^\]]*\]\s*)*(?:private\s+)?axiom\s+", body, re.M):
        raise SystemExit(f"Project axiom declaration in {source.name}")
    scopes = []
    for line in body.splitlines():
        line = line.strip()
        namespace = re.match(r"^namespace\s+([\w.]+)", line)
        if namespace:
            scopes.append(("namespace", namespace.group(1)))
            continue
        if re.match(r"^(?:noncomputable\s+)?section\b", line):
            scopes.append(("section", ""))
            continue
        if re.match(r"^end(?:\s|$)", line):
            if not scopes:
                raise SystemExit(f"Unbalanced scope in {source.name}: {line}")
            scopes.pop()
            continue
        declaration = re.match(r"^(?:@\[[^\]]*\]\s*)*(?:(private|protected)\s+)?(?:theorem|lemma)\s+(\w+)", line)
        if declaration and declaration.group(1) != "private":
            prefix = ".".join(name for kind, name in scopes if kind == "namespace")
            if not prefix:
                raise SystemExit(f"Missing explicit namespace in {source.name}")
            names.append(prefix + "." + declaration.group(2))
    hashes[str(source.relative_to(ROOT))] = hashlib.sha256(source.read_bytes()).hexdigest()
if not names:
    raise SystemExit("No public theorems found for the axiom audit.")
for filename in ["CoRe.lean", "lean-toolchain", "lakefile.toml", "lake-manifest.json", "verify.py"]:
    hashes[filename] = hashlib.sha256((ROOT / filename).read_bytes()).hexdigest()
audit = OUT / "Audit.lean"
audit.write_text("import CoRe\n\n" + "\n".join("#print axioms " + n for n in names) + "\n",
                 encoding="utf-8")
output = run(["lake", "env", "lean", str(audit.relative_to(ROOT))], "axioms.log")
if source_snapshot() != initial_hashes:
    raise SystemExit("Proof sources changed during the kernel and axiom audit; rerun on stable sources.")
dependencies = {}
for match in re.finditer(r"'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", output):
    dependencies[match.group(1)] = [x.strip() for x in (match.group(2) or "").split(",") if x.strip()]
missing = sorted(set(names) - dependencies.keys())
allowed = {"propext", "Quot.sound", "Classical.choice"}
unexpected = {n: sorted(set(a) - allowed) for n, a in dependencies.items() if set(a) - allowed}
receipt = {"lean_version": run(["lake", "env", "lean", "--version"], "lean_version.log").strip(),
           "theorems": dependencies, "theorem_count": len(dependencies),
           "missing_axiom_reports": missing, "unexpected_axioms": unexpected, "source_sha256": hashes,
           "kernel_and_axiom_check_passed": not missing and not unexpected,
           "sources_unchanged_during_audit": True,
           "coverage_is_a_separate_requirement": True}
(OUT / "receipt.json").write_text(json.dumps(receipt, ensure_ascii=False, indent=2), encoding="utf-8")
if missing or unexpected:
    raise SystemExit(f"Axiom audit failed. Missing {missing}, unexpected {unexpected}")
print(f"Kernel build and axiom audit passed for {len(dependencies)} theorems.")
