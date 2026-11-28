from pathlib import Path
from fractions import Fraction as Q
from hashlib import sha256
import csv,json
def rd(n):
 return {(int(i),int(j)):tuple(map(Q,p)) for l,i,j,*p in csv.reader(open(f'if87-hinge{n}.csv')) if int(l)==0}
D,E=rd(125),rd(131);assert len(D)==625
assert all(max(a[0],b[0])<=min(a[1],b[1]) and max(a[2],b[2])<=min(a[3],b[3]) for k in D for a,b in [(D[k],E[k])])
def sub(X,Y):return X[0]-Y[0],X[1]-Y[1]
def mul(X,Y):return X[0]*Y[0],X[0]*Y[1]+X[1]*Y[0]
def div(X,Y):
 v=X[0]/Y[0]
 return v,(X[1]-v*Y[1])/Y[0]
r={k:((a+b)/2,(c+d)/2) for k,(a,b,c,d) in D.items()}
A=r.copy();for_export=[]
def emit(q):
 u=10**28
 a=q*u//1;b=-(-q*u//1)
 def f(x):
  sig='-' if x<0 else '';z=str(abs(x)).zfill(29)
  return sig+z[:-28]+'.'+z[-28:]
 return f(a)+' '+f(b)
for k in range(1,8):
 i,j=max(r,key=lambda p:abs(r[p][0]))
 U=[r[(x,j)] for x in range(25)];T=[div(r[(i,y)],r[(i,j)]) for y in range(25)]
 r={(x,y):sub(r[x,y],mul(U[x],T[y])) for x,y in r}
 e0=max((abs(r[p][0])+(D[p][1]-D[p][0])/2)/D[p][0] for p in D)
 e1=max((abs(r[p][1])+(D[p][3]-D[p][2])/2)/D[p][0] for p in D)
 for_export.append([str(e0),str(e1)])
 print(k,(i,j),float(e0),float(e1))
 for name,C in [('near',U),('det',T)]:
  Path(f'if87-rank-{k}-{name}.txt').write_text('\n'.join(emit(x)+' '+emit(y) for x,y in C)+'\n')
 if k==2:break
assert k==2 and e0<Q('1.20e-6') and e1<Q('1.66e-5')
Path('if87-rank.json').write_text(json.dumps(dict(rank=k,all625_cross_rule_overlaps=True,mode='unscaled physical degree24 Bernstein; true h6/h2 uncentered physical k',rank_history=for_export,residue_value_k=[str(e0),str(e1)]),indent=2)+'\n')
