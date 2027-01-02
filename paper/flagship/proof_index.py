#!/usr/bin/env python3
"""Write proofs/README.md: for each section of the article, its statements and their complete proofs.

    python3 -I paper/flagship/proof_index.py           write the index
    python3 -I paper/flagship/proof_index.py --check   fail if it is stale

The source is the article itself: the links \\repo{path}{text} and \\lean{file}{theorem} are listed under the last
statement before them. Nobody edits the index by hand.
"""
import re, sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
OUT = ROOT / 'proofs' / 'README.md'
KINDS = 'theorem|proposition|lemma|corollary|definition|remark|example'
TOKEN = re.compile(r'\\section\{(?P<section>(?:[^{}]|\{[^{}]*\})*)\}'
                   r'|\\begin\{(?P<kind>' + KINDS + r')\}(?:\[(?P<title>(?:[^][]|\[[^]]*\])*)\])?'
                   r'|\\repo\{(?P<path>[^}]*)\}\{(?P<text>(?:[^{}]|\{[^{}]*\})*)\}'
                   r'|\\lean\{(?P<file>[^}]*)\}\{(?P<name>[^}]*)\}')


def plain(tex):
    tex = re.sub(r'\s+', ' ', tex).strip()
    return tex.replace('~', ' ').replace('--', '–').replace("\\'e", 'é').replace('\\_', '_')


def main():
    main_tex = re.sub(r'(?<!\\)%.*', '', (HERE / 'main.tex').read_text())
    body, _, back = main_tex.partition('\\appendix')
    lines = ['# Where the proofs are', '',
             'Written by `paper/flagship/proof_index.py` from the [article](../paper/flagship/main.pdf); do not edit by hand.',
             'A statement without an entry is proved in the article itself.', '',
             '- `proofs/`: proofs written for the article, one file per topic',
             '- `n1/research/overlap_adjoint_20261205/`: the proof notes of the construction',
             '- `formal/overlay/`: Lean proofs', '']
    number = 0
    for name in re.findall(r'\\input\{chapters/(sec\d\d)\}', body):
        path = HERE / 'chapters' / (name + '.tex')
        if not path.exists():
            continue
        text = re.sub(r'(?<!\\)%.*', '', path.read_text())
        number += 1
        count, current, rows, heading = 0, 'Introduction to the section', [], ''
        for m in TOKEN.finditer(text):
            if m['section'] is not None:
                heading = plain(m['section'])
            elif m['kind']:
                count += 1
                current = f"{m['kind'].capitalize()} {number}.{count}" + (f" ({plain(m['title'])})" if m['title'] else '')
            elif m['path'] is not None:
                target = m['path'].replace('\\_', '_')
                rows.append((current, f"[{plain(m['text'])}](../{target})"))
            else:
                rows.append((current, f"[`{m['name']}`](../formal/overlay/{m['file']})"))
        if not rows:
            continue
        lines += [f'## {number}. {heading}', '', '| Statement | Complete proof |', '|---|---|']
        for statement in dict.fromkeys(r[0] for r in rows):
            links = dict.fromkeys(l for s, l in rows if s == statement)
            lines.append(f"| {statement} | {'; '.join(links)} |".replace('\\|', '‖'))
        lines.append('')
    out = '\n'.join(lines)
    if '--check' in sys.argv:
        sys.exit('proofs/README.md is stale' if not OUT.exists() or OUT.read_text() != out else 0)
    OUT.parent.mkdir(exist_ok=True)
    OUT.write_text(out)
    print(out.count('\n| ') , 'rows')


if __name__ == '__main__':
    main()
