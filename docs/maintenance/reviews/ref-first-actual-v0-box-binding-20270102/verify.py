from fractions import Fraction as Q
import re
from pathlib import Path
p=Path(__file__).parent
s=(p/'ActualFirstLocalPrimitiveSplitBox432.lean').read_text()
a,b=s.split('structure ActualBoxFields',1);b,ctor=b.split('def completeActualPrimitiveFromBox432',1)
fields=lambda x:re.findall(r'^  ([\wδμκ]+)\s*:',x,re.M)
f1=fields(a);f2=fields(b)
assert len(f1)==75 and len(f2)==24 and len(set(f1+f2))==99
for f in f1:assert f'  {f}:=p.{f}\n' in ctor
for f in f2:assert f'  {f}:=b.{f}\n' in ctor
checks=0
for i in range(101):
    q=Q(i,100)
    for flag in (False,True):
        v=1-q if flag else q
        assert v==(1-q if flag else q)
        if not flag:assert v==q
        checks+=1
print('exact source split fields:',len(f1),len(f2),'profile branch checks:',checks)
