"""Flag engineering-style wording in manuscript sources, built PDFs and figure SVG text.

Exit status 1 when any blacklisted phrase survives outside the whitelist.
Usage: python -B scripts/check_wording.py [--tex] [--pdf] [--svg]   (default: all three)
"""
from pathlib import Path
import re
import sys
sys.stdout.reconfigure(encoding='utf-8')

ROOT = Path(__file__).resolve().parents[1]
BAN = [r'\bM1[ab]?\b', r'\bE[126]\b', r'\bv[56]\b', r'cohort', r'payload', r'\bCompact\b',
       r'compact[-_ ]\d', r'compact (model|arm|seed|runs?)', r'_compact',
       r'\bRTX\b', r'\bGPUs?\b', r'H200', r'\bhours?\b', r'wall-clock', r'\bhash(es)?\b',
       r'\bSHA-?256\b', r'\bsha256\b',
       r'receipt', r'ledger', r'\bexport', r'metadata', r'artifact', r'\bexecutions?\b',
       r'\bexecuted\b', r'registered', r'registration', r'\bpilot', r'\bofficial\b',
       r'formal (test|evaluation|K)', r'\bGate\b', r'\bgate\b', r'\\texttt', r'r_rf', r'_ck\b',
       r's3_final', r'mathlib', r'(?<![\d.])4\.33\.\d', r'\bWTA\b', r'no-grad', r'preupdate', r'offline',
       r'measured sav', r'bit identity', r'checkpoint bytes', r'recomputation',
       r'activation checkpointing', r'\bhost\b', r'queue', r'server', r'Game24',
       r'frozen (run|export|cohort|validation|diagnostic|example|controls?|degraded|parent|'
       r'trajectories|coverage|episodic|seed|October|selection|occupancy)',
       r'\bcode (version|cohort)s?\b', r'\bspecification name\b', r'\breadout metadata\b',
       r'\bdeployed\b', r'training logs?', r'stored (readouts?|weights)', r'per-puzzle rows',
       r'intermediate activations', r'refill arm', r'run-0 comparison', r'\bScratch,',
       # Table shorthand removed on 2026-11-17 (headers and row labels).
       r'K8 chain', r'K1 correct', r'count column', r'noise streams?', r'continued segment',
       r'final \$-\$ peak', r'continued \$-\$ base', r'repair requires', r'no cost requires']
PATTERN = re.compile('|'.join(BAN))
SKIP_TEX = {'legacy_numbers.tex', 'legacy_audit_numbers.tex', 'result_numbers.tex', 'macros.tex'}


def tex_files():
    main = (ROOT / 'main.tex').read_text(encoding='utf-8')
    names = re.findall(r'\\input\{([^}]+)\}', main)
    files = [ROOT / 'main.tex'] + [ROOT / (n if n.endswith('.tex') else n + '.tex') for n in names]
    return [f for f in files if f.name not in SKIP_TEX]


def strip_comments(text):
    """Drop comments and the keys of \\ref/\\label/\\cite/\\includegraphics, which never reach the PDF."""
    text = '\n'.join(re.sub(r'(?<!\\)%.*', '', line) for line in text.splitlines())
    return re.sub(r'\\(ref|eqref|label|citep?|citet|includegraphics(\[[^\]]*\])?)\{[^}]*\}', r'\\\1{}', text)


def scan(label, text):
    hits = []
    for number, line in enumerate(text.splitlines(), 1):
        for match in PATTERN.finditer(line):
            hits.append(f'{label}:{number}: {match.group(0)!r} in {line.strip()[:110]!r}')
    return hits


def pdf_texts():
    import fitz
    for pdf in [ROOT / 'CoRe.pdf']:
        with fitz.open(pdf) as doc:
            yield pdf.relative_to(ROOT).as_posix(), '\n'.join(page.get_text() for page in doc)


def svg_texts():
    from xml.etree import ElementTree
    files = sorted((ROOT / 'figures').glob('fig_*.svg')) + sorted((ROOT / 'figures/method_candidates').glob('[AB]/fig.svg'))
    for svg in files:
        tree = ElementTree.parse(svg)
        words = [''.join(node.itertext()) for node in tree.iter() if node.tag.endswith(('text', 'tspan'))]
        yield svg.relative_to(ROOT).as_posix(), '\n'.join(w for w in words if w.strip())


def main(argv):
    modes = {a.lstrip('-') for a in argv} or {'tex', 'pdf', 'svg'}
    hits = []
    if 'tex' in modes:
        for f in tex_files():
            hits += scan(f.relative_to(ROOT).as_posix(), strip_comments(f.read_text(encoding='utf-8')))
    if 'pdf' in modes:
        for label, text in pdf_texts():
            hits += scan(label, text)
    if 'svg' in modes:
        for label, text in svg_texts():
            hits += scan(label, text)
    for h in hits:
        print(h)
    print(f'{len(hits)} engineering-wording hits ({", ".join(sorted(modes))})')
    return 1 if hits else 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
