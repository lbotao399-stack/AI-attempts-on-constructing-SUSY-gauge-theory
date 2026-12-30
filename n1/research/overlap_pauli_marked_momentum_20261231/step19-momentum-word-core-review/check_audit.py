import re,sys
from pathlib import Path
d=Path(sys.argv[1]);a=(d/'Audit.lean').read_text()
out=Path(sys.argv[2]).read_text()
expected=set(re.findall(r'^#print axioms (\S+)',a,re.M))
public={"Step19Prep.WordMomentum."+n for f in d.glob('*.lean') if f.name!='Audit.lean' for n in re.findall(r'^(?:@\[simp\] )?(?:abbrev|theorem|def) (\w+)',f.read_text(),re.M)}
standard=re.findall(r"'([^']+)' depends on axioms: \[([^\]]+)\]",out)
free=re.findall(r"'([^']+)' does not depend on any axioms",out)
names={n for n,_ in standard}|set(free)
assert expected==public==names
assert len(standard)+len(free)==len(names)==47
for n,ax in standard:
    assert set(s.strip() for s in ax.split(',')) <= {'propext','Classical.choice','Quot.sound'},(n,ax)
assert 'sorryAx' not in out and 'error:' not in out and 'warning:' not in out
print('PASS exact 47 distinct public declarations,',len(standard),'standard and',len(free),'axiom-free.')
