"""Compile the public preprint with the bundled style and BibTeX."""
import os
from pathlib import Path
import re
import shutil
import subprocess

ROOT = Path(__file__).resolve().parent


def build():
    out = ROOT / "build"
    out.mkdir(exist_ok=True)
    env = os.environ.copy()
    for var in ("TEXINPUTS", "BSTINPUTS", "BIBINPUTS"):
        env[var] = os.pathsep.join((str(ROOT / "template"), str(ROOT), env.get(var, "")))
    latex = ["pdflatex", "-interaction=nonstopmode", "-halt-on-error",
             "-file-line-error", "-output-directory=build", "main.tex"]
    for n, cmd in enumerate((latex, ["bibtex", "main"], latex, latex, latex)):
        with (out / f"pass{n}.txt").open("wb") as log:
            subprocess.run(cmd, cwd=out if n == 1 else ROOT, env=env,
                           check=True, stdout=log, stderr=subprocess.STDOUT)
    log = (out / "main.log").read_text(encoding="latin1")
    if re.search(r"undefined (?:references|citations)|Citation .* undefined|multiply defined|Rerun to get", log):
        raise RuntimeError("Unresolved references. See build/main.log.")
    aux = (out / "main.aux").read_text(encoding="latin1")
    end = re.search(r"\\newlabel\{end:main\}\{\{[^}]*\}\{(\d+)\}", aux)
    if not end:
        raise RuntimeError("Missing end of main text")
    # Deferred floats may occupy an additional page after the end of the text.
    floats = re.findall(r"\\newlabel\{(?:fig|tab|alg):[^}]+\}\{\{[^}]*\}\{(\d+)\}", aux.split(r"\bibstyle")[0])
    last_page = max(map(int, [end.group(1), *floats]))
    print("Last main page including floats:", last_page)
    if last_page > 8:
        raise RuntimeError("Main text or a main float exceeds the eight-page preprint budget.")
    shutil.copyfile(out / "main.pdf", ROOT / "CoRe.pdf")
    print("Wrote", ROOT / "CoRe.pdf")


if __name__ == "__main__":
    build()

