from pathlib import Path
from fractions import Fraction as Q
from hashlib import sha256
import csv,json
V={};exec(Path('native48_orbit_shell_sixth_detached_data.py').read_text().split('n=int(sys.argv')[0],V)
q=(2,7,8,4);a=(1,7,8,3);b=(3,7,8,5)
W=(V['X']|V['Q']|{V['bridge'],(1,6,5,3),(4,7,4,4),(4,7,6,2),(3,8,5,1),(3,8,7,1)})-set(map(tuple,V['D']['boundary']))
assert len(W)==85 and V['go'][q]&W=={a,b}
co=V['co'];mm=V['mm'];nb=V['neighbors'];F=V['fin'][q]
assert len(F)==4 and not(F&{tuple(x) for x in V['RE']['physical_new_C1']})
for c in F:
 h=mm([co(c,j) for j in set(nb(c))-W-{q}]);n=set(nb(c))&W
 assert h==([6,0,0] if n else [7,0,0]) and len(n)<=1 and all(co(c,j)==(1,0) for j in n|{q})
assert mm([co(q,z) for z in set(nb(q))-V['C1'].keys()])==[4,0,0]
assert V['RE']['clean_restricted_pipes'][1][2]==list(a)
# Mirror has the same scalar profile as q0; take physical d_k by undoing old +4.
def rd(n):
 return {(int(i),int(j)):tuple(map(Q,p)) for l,i,j,*p in csv.reader(open(f'hinge-close{n}.csv')) if int(l)==0}
D,E=rd(125),rd(131);assert len(D)==625
assert all(max(a[0],b[0])<=min(a[1],b[1]) and max(a[2],b[2])<=min(a[3],b[3]) for k in D for a,b in [(D[k],E[k])])
def sub(X,Y):return X[0]-Y[0],X[1]-Y[1]
def mul(X,Y):return X[0]*Y[0],X[0]*Y[1]+X[1]*Y[0]
def div(X,Y):
 v=X[0]/Y[0]
 return v,(X[1]-v*Y[1])/Y[0]
r={k:((a+b)/2,(c+d-4*(a+b))/2) for k,(a,b,c,d) in D.items()}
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
 e1=max((abs(r[p][1])+(D[p][3]-D[p][2]+4*(D[p][1]-D[p][0]))/2)/D[p][0] for p in D)
 for_export.append([str(e0),str(e1)])
 print(k,(i,j),float(e0),float(e1))
 for name,C in [('near',U),('det',T)]:
  Path(f'if86-rank-{k}-{name}.txt').write_text('\n'.join(emit(x)+' '+emit(y) for x,y in C)+'\n')
 if e0<Q('1e-9') and e1<Q('1e-7'):break
assert k<=5 and e0<Q('1e-9') and e1<Q('1e-7')
Path('if86-rank.json').write_text(json.dumps(dict(rank=k,all625_cross_rule_overlaps=True,mode='unscaled physical degree24 Bernstein; original q0 source-free k center undone',rank_history=for_export,residue_value_k=[str(e0),str(e1)]),indent=2)+'\n')
