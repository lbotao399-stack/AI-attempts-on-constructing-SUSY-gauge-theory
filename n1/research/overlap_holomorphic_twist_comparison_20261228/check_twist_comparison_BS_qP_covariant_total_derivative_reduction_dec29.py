from fractions import Fraction as Q
from itertools import permutations
from collections import defaultdict
# monomial (ordered even labels, increasing odd labels). labels (name,color)
odd=set(['x','y','u','z','v','w','t','a','d']) # a=c111,d=c222,w=c112,t=c122
def var(name,c):
 return {((name,c),):Q(1)}
def mul(A,B):
 out=defaultdict(Q)
 for X,a in A.items():
  for Y,b in B.items():
   Z=X+Y; O=[x for x in Z if x[0] in odd];E=[x for x in Z if x[0] not in odd]
   if len(set(O))!=len(O):continue
   s=(-1)**sum(O[i]>O[j] for i in range(len(O)) for j in range(i+1,len(O)))
   out[tuple(sorted(E)+sorted(O))]+=a*b*s
 return {x:v for x,v in out.items() if v}
def plus(*As):
 o=defaultdict(Q)
 for A in As:
  for x,v in A.items():o[x]+=v
 return {x:v for x,v in o.items() if v}
def sc(a,A):return {x:a*v for x,v in A.items() if a*v}
def eps(a,b,c):return 0 if len({a,b,c})<3 else (-1)**sum(i>j for i,j in [(a,b),(a,c),(b,c)])
def E(x,y,z):
 return plus(*(sc(eps(a,b,c),mul(mul(var(x,a),var(y,b)),var(z,c))) for a,b,c in permutations(range(3))))
def dot(x,y):return plus(*(mul(var(x,c),var(y,c)) for c in range(3)))
K=var('kap',0)
def br(x,c):return plus(*(sc(eps(c,d,e),mul(var('b',d),var(x,e))) for d,e in permutations([i for i in range(3) if i!=c])))
def Dv(name,c,i):
 common={'x':('u','z'),'y':('z','v'),'b':('b1','b2'),'b1':('b11','b12'),'b2':('b12','b22')}
 if name in common:return var(common[name][i-1],c)
 if name=='z':return var('w' if i==1 else 't',c)
 if name=='u' and i==2:return plus(var('w',c),sc(-1,mul(K,br('x',c))))
 if name=='v' and i==1:return plus(var('t',c),mul(K,br('y',c)))
 if name=='u' and i==1:return var('a',c)
 if name=='v' and i==2:return var('d',c)
 if name=='kap':return {}
 raise ValueError(name,c,i)
def D(A,i):
 return plus(*(sc(v,mul(mul({X[:j]:Q(1)},Dv(*z,i)),{X[j+1:]:Q(1)})) for X,v in A.items() for j,z in enumerate(X)))
def div(U,V):return plus(D(U,2),sc(-1,D(V,1)))
PA=plus(E('x','x','b22'),sc(-2,E('x','y','b12')),E('y','y','b11'))
PB=plus(E('x','v','b1'),sc(-1,E('x','z','b2')),sc(-1,E('y','z','b1')),E('y','u','b2'))
PC=plus(E('u','v','b'),sc(-1,E('z','z','b')))
M1=plus(E('x','x','b2'),sc(-1,E('x','y','b1')))
M2=plus(E('x','y','b2'),sc(-1,E('y','y','b1')))
N1=plus(E('x','z','b'),sc(-1,E('y','u','b')))
N2=plus(E('x','v','b'),sc(-1,E('y','z','b')))
BS=mul(dot('b','b'),dot('x','y'))
BB=mul(dot('x','b'),dot('y','b'))
LB=plus(BS,sc(-1,BB))
DM=div(M1,M2);DN=div(N1,N2)
assert DM==plus(PA,sc(-1,PB))
assert DN==plus(sc(-1,PB),sc(-2,PC),sc(-2,mul(K,LB)))
P=plus(sc(-Q(1,12),PA),sc(-Q(1,6),PB))
assert P==plus(sc(-Q(1,12),DM),sc(Q(1,4),DN),sc(Q(1,2),PC),sc(Q(1,2),mul(K,LB)))
# R free divergence using derivative of second factor jets symmetric; add rank4 symbols
odd.update(['a1','a2','w1','w2','t1','t2','d1','d2'])
def Dv_free(name,c,i):
 if name in ('a','w','t','d'):
  # symmetric rank4 determined by number of 2 indices, choose a1...a5
  j={'a':0,'w':1,'t':2,'d':3}[name]+(i==2)
  nm='h'+str(j);odd.add(nm);return var(nm,c)
 if name in ('u','v','z'):
  return var({'u':('a','w'),'z':('w','t'),'v':('t','d')}[name][i-1],c)
 return Dv(name,c,i)
Dv=Dv_free
W1=plus(dot('u','t'),sc(-2,dot('z','w')),dot('v','a'))
W2=plus(dot('u','d'),sc(-2,dot('z','t')),dot('v','w'))
R=plus(dot('a','d'),sc(-3,dot('w','t')))
assert div(W1,W2)==sc(-2,R)
print('PASS total derivative covariant commutator P identity and free R divergence',len(DM),len(DN),len(R))
