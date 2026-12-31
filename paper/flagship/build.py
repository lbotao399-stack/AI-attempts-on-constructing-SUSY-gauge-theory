#!/usr/bin/env python3
"""Build and check the flagship article (see STANDARD.md).

    python3 -I paper/flagship/build.py            compile and check; writes main.pdf and build.json
    python3 -I paper/flagship/build.py --no-tex   check the sources only

Exit code 0 only if every check passes. Needs `tectonic` to compile.
Environment: TECTONIC = path of the tectonic program.
"""
import hashlib, json, os, re, shutil, subprocess, sys, tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PAGES = range(110, 126)
FORBIDDEN = [r'\bconditional(ly)?\b(?! (expectation|integral|probabilit|measure|law|densit|distribution|on\b))',
             r'\bAI\b(?=.*\breview)', r'\bnot (been )?checked\b', r'\bwe do not claim\b',
             r'\\newcommand', r'\\begin\{external\}', r'\\nov\b', r'\\note\b', r'\\src\b', r'\bTODO\b', r'\?\?']


def strip_comments(text):
    return re.sub(r'(?<!\\)%.*', '', text)


def digest(names):
    """One digest of all sources, as paper/score.py computes it."""
    files = [HERE / 'main.tex', HERE / 'preamble.tex'] + [HERE / f'{n}.tex' for n in names]
    lines = '\n'.join(hashlib.sha256(p.read_bytes()).hexdigest() for p in files if p.exists())
    return hashlib.sha256(lines.encode()).hexdigest()


def tracked():
    """Paths of this branch and of main, also those outside a sparse checkout. The links point to main."""
    paths = set()
    for args in (['ls-files'], ['ls-tree', '-r', '--name-only', 'origin/main']):
        run = subprocess.run(['git', '-C', str(ROOT)] + args, capture_output=True, text=True)
        if run.returncode == 0:
            paths |= set(run.stdout.split('\n'))
    return paths


def main():
    problems = []
    main_tex = strip_comments((HERE / 'main.tex').read_text())
    names = re.findall(r'\\input\{(chapters/[^}]+)\}', main_tex)
    sources = {'main.tex': main_tex}
    for name in names:
        path = HERE / (name + '.tex')
        if not path.exists():
            problems.append(f'missing file {name}.tex')
            continue
        sources[name + '.tex'] = strip_comments(path.read_text())
    for path in sorted((HERE / 'chapters').glob('*.tex')):
        if f'chapters/{path.stem}' not in names:
            problems.append(f'chapters/{path.name} is not part of the article')
    text = '\n'.join(sources.values())

    # wording and macros
    for name, body in sources.items():
        for pattern in FORBIDDEN:
            for hit in re.finditer(pattern, body):
                line = body.count('\n', 0, hit.start()) + 1
                problems.append(f'{name}:{line}: "{hit.group(0)}" ({pattern})')

    # labels, references, citations
    labels = re.findall(r'\\label\{([^}]*)\}', text)
    for label in sorted({l for l in labels if labels.count(l) > 1}):
        problems.append(f'label defined twice: {label}')
    refs = {r.strip() for g in re.findall(r'\\(?:eq|page|auto|c|C)?ref\*?\{([^}]*)\}', text) for r in g.split(',')}
    for ref in sorted(refs - set(labels) - {'step' + n for n in re.findall(r'\\step\{(\d\d)\}', text)}):
        problems.append(f'undefined reference: {ref}')
    items = re.findall(r'\\bibitem(?:\[[^]]*\])?\{([^}]*)\}', text)
    cites = {c.strip() for g in re.findall(r'\\cite[tp]?(?:\[[^]]*\])*\{([^}]*)\}', text) for c in g.split(',')}
    for key in sorted(cites - set(items)):
        problems.append(f'undefined citation: {key}')
    for key in sorted(set(items) - cites):
        problems.append(f'reference never cited: {key}')

    # each of the thirty steps exactly once
    steps = re.findall(r'\\step\{(\d\d)\}', text)
    for n in range(1, 31):
        if steps.count(f'{n:02d}') != 1:
            problems.append(f'step {n:02d} is stated {steps.count(f"{n:02d}")} times')

    # targets of the links into the repository
    files = tracked()
    exists = lambda p: p in files or (ROOT / p).exists() or any(f.startswith(p.rstrip('/') + '/') for f in files)
    links = [m.split('#')[0] for m in re.findall(r'\\repo\{([^}]*)\}', text)]
    for target in sorted(set(links)):
        if not exists(target.replace('\\_', '_')):
            problems.append(f'link without target: {target}')
    for path, theorem in sorted(set(re.findall(r'\\lean\{([^}]*)\}\{([^}]*)\}', text))):
        full = ROOT / 'formal' / 'overlay' / path
        if not exists(f'formal/overlay/{path}'):
            problems.append(f'Lean file not found: {path}')
        elif full.exists() and not re.search(r'\b(theorem|lemma|def|structure)\s+' + re.escape(theorem.split('.')[-1]) + r'\b', full.read_text()):
            problems.append(f'{theorem} is not in {path}')

    pages = None
    if '--no-tex' in sys.argv:
        # main.pdf must belong to these sources and have the prescribed length
        last = json.loads((HERE / 'build.json').read_text()) if (HERE / 'build.json').exists() else {}
        if last.get('tex') != digest(names):
            problems.append('main.pdf is older than the sources; run build.py')
        if last.get('pages') not in PAGES:
            problems.append(f"{last.get('pages')} pages, allowed are {PAGES[0]} to {PAGES[-1]}")
    else:
        tool = os.environ.get('TECTONIC') or shutil.which('tectonic')
        if not tool:
            problems.append('tectonic not found; set TECTONIC')
        else:
            with tempfile.TemporaryDirectory() as tmp:
                run = subprocess.run([tool, '-X', 'compile', '--keep-logs', '--outdir', tmp, 'main.tex'],
                                     cwd=HERE, capture_output=True, text=True)
                pdf = Path(tmp) / 'main.pdf'
                if run.returncode or not pdf.exists():
                    problems.append('LaTeX failed:\n' + run.stderr[-3000:])
                else:
                    log = (Path(tmp) / 'main.log').read_text(errors='replace')
                    for width, where in re.findall(r'Overfull \\hbox \(([\d.]+)pt too wide\)([^\n]*)', log):
                        if float(width) > 10:
                            problems.append(f'line {width}pt too wide{where}')
                    pages = int(re.findall(r'Output written on [^(]*\((\d+) page', log.replace('\n', ''))[-1])
                    if pages not in PAGES:
                        problems.append(f'{pages} pages, allowed are {PAGES[0]} to {PAGES[-1]}')
                    shutil.copy(pdf, HERE / 'main.pdf')
                    (HERE / 'build.json').write_text(json.dumps({'tex': digest(names), 'pages': pages}, indent=1) + '\n')

    print(f'{len(sources)} files, {len(labels)} labels, {len(cites)} citations, {len(set(links))} links'
          + (f', {pages} pages' if pages else ''))
    for problem in problems:
        print('FAIL', problem)
    print('OK' if not problems else f'{len(problems)} problems')
    return bool(problems)


if __name__ == '__main__':
    sys.exit(main())
