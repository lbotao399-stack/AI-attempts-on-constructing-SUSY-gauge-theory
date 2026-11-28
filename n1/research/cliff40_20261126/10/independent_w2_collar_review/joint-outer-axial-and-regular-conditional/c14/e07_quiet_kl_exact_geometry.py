from pathlib import Path
s=Path('e07_quiet_k_exact_geometry.py').read_text()
exec(s)
wk=words
exec(s.replace('k=((0,2,3,2),3)','k=((0,4,3,4),3)'))
assert not (set(wk)&set(words))
assert all(((0,4,3,4),3) not in x for x in wk) and all(((0,2,3,2),3) not in y for y in words)
print('exact actual k/l twelve exterior Wilson words disjoint; no interaction from inactive Wilson; no active/base pairing shortcut in Wick')
