#!/usr/bin/env python3
"""Check literal native Lean verifier donor/dependency SHA-1 pins against source bytes.

This checks exact blob identity, not proof truth or Lean replay. It deliberately
only inspects the top-level literal DONOR_PINS and DEPENDENCIES dictionaries
used by native research replay scripts; nonliteral/other schemas are outside
this audit and are listed rather than silently treated as checked.
"""
import ast
import hashlib
from pathlib import Path
import sys

ROOT=Path(__file__).resolve().parents[2]
RESEARCH=ROOT/'n1/research'
DONOR=RESEARCH/'mass_gap_formal_20261227/XuGap'

def gid(path):
    data=path.read_bytes()
    return hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()

def main():
    count=0; scripts=0; bad=[]; skipped=[]
    for f in sorted(RESEARCH.glob('*/verify.py')):
        tree=ast.parse(f.read_text())
        saw=False
        for node in tree.body:
            if not isinstance(node,ast.Assign) or len(node.targets)!=1 or not isinstance(node.targets[0],ast.Name): continue
            key=node.targets[0].id
            if key not in ('DONOR_PINS','DEPENDENCIES'): continue
            try: data=ast.literal_eval(node.value)
            except (TypeError,ValueError,SyntaxError): skipped.append(f'{f.relative_to(ROOT)}:{key} nonliteral'); continue
            if not isinstance(data,dict): skipped.append(f'{f.relative_to(ROOT)}:{key} not dict'); continue
            if isinstance(node.value,ast.Dict) and len(node.value.keys)!=len(data):
                bad.append(f'{f.relative_to(ROOT)}:{key}: duplicate literal key');continue
            for name,entry in data.items():
                if key=='DONOR_PINS': path=DONOR/name; expected=entry
                elif isinstance(entry,(list,tuple)) and len(entry)==2: path=RESEARCH/entry[0]/name; expected=entry[1]
                else: skipped.append(f'{f.relative_to(ROOT)}:{key}:{name} other schema');continue
                if not isinstance(expected,str) or len(expected)!=40 or any(c not in '0123456789abcdef' for c in expected):
                    bad.append(f'{f.relative_to(ROOT)}:{key}:{name} malformed literal SHA');continue
                if not path.resolve().is_relative_to(RESEARCH.resolve()): raise ValueError('nonresearch source path')
                count+=1;saw=True
                got=gid(path) if path.is_file() else 'MISSING'
                if got!=expected:bad.append(f'{f.relative_to(ROOT)}:{key}:{name}: {expected} != {got}')
        scripts+=saw
    for msg in skipped: print('OUT OF SCOPE',msg)
    for msg in bad: print('FAIL',msg)
    print(f'{count} literal pins in {scripts} native verifier scripts checked; {len(bad)} mismatches.')
    if bad or not count: sys.exit(1)
if __name__=='__main__': main()
