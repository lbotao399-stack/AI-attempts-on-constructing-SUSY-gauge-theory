import itertools
from fractions import Fraction as F
n=0
for sizes in [(1,2,3),(2,2,2),(0,1,3),(4,0,2)]:
 vals=[[F((i+j)%5-2,3) for j in range(s)] for i,s in enumerate(sizes)]
 left=F(1)
 for v in vals:left*=1+sum(v)
 right=F(0)
 for choice in itertools.product(*([None]+list(range(s)) for s in sizes)):
  labels=[(k,v) for k,v in enumerate(choice) if v is not None]
  assert len({k for k,v in labels})==len(labels)
  w=F(1);full=F(1)
  for k,v in labels:w*=vals[k][v]
  for k,v in enumerate(choice):full*=1 if v is None else vals[k][v]
  assert w==full;right+=w;n+=1
 assert right==left
print('PASS:',n,'exact exclusive selected-label product checks incl empty variants')
