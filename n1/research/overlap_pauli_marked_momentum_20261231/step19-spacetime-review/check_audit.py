import re,sys
from pathlib import Path
d=Path(sys.argv[1]);a=(d/'Audit.lean').read_text()
out=Path(sys.argv[2]).read_text();extra=Path(sys.argv[3]).read_text()
expected=set(re.findall(r'^#print axioms (\S+)',a,re.M))
public={"Step19Prep.Spacetime."+n for f in d.glob('*.lean') if f.name!='Audit.lean' for n in re.findall(r'^(?:@\[simp\] )?(?:theorem|def) (\w+)',f.read_text(),re.M)}
abbreviations={"Step19Prep.Spacetime."+n for f in d.glob('*.lean') if f.name!='Audit.lean' for n in re.findall(r'^abbrev (\w+)',f.read_text(),re.M)}
assert abbreviations=={'Step19Prep.Spacetime.spacePart'}
def validate(o,ex):
    standard=re.findall(r"'([^']+)' depends on axioms: \[([^\]]+)\]",o)
    free=re.findall(r"'([^']+)' does not depend on any axioms",o)
    names={n for n,_ in standard}|set(free)
    assert ex==names and len(standard)+len(free)==len(names)
    for n,ax in standard:
        assert set(s.strip() for s in ax.split(',')) <= {'propext','Classical.choice','Quot.sound'},(n,ax)
    assert 'sorryAx' not in o and 'error:' not in o and 'warning:' not in o
    return len(standard),len(free)
assert expected==public and len(expected)==105
print('PASS exact all 105 public theorem/def statements, standard/free:',validate(out,expected))
print('PASS extra public spacePart abbreviation, standard/free:',validate(extra,abbreviations))
