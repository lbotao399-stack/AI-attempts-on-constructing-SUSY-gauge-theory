import sympy as s
from itertools import product
D=range(4); B=range(2); I=s.I; q=s.Rational
G=[s.Matrix([[0,0,0,-I],[0,0,-I,0],[0,I,0,0],[I,0,0,0]]),
s.Matrix([[0,0,0,-1],[0,0,1,0],[0,1,0,0],[-1,0,0,0]]),
s.Matrix([[0,0,-I,0],[0,0,0,I],[I,0,0,0],[0,-I,0,0]]),
s.Matrix([[0,0,1,0],[0,0,0,1],[1,0,0,0],[0,1,0,0]])]
# exact convention of check_overlap_supercharge_action and CurrentContacts
BACK=(G[3]*G[1]).inv()
EPS=BACK[2:4,2:4]
V=[(g*BACK)[:2,2:4] for g in G]
BASE=s.Matrix(4,4,lambda z,m:V[m][z//2,z%2]).inv()
SPIN={(a,b):(G[a]*G[b]-G[b]*G[a])[2:4,2:4]/4 for a,b in product(D,repeat=2)}
d=lambda x,y:int(x==y)
low={(u,m,a):s.simplify((V[m][u,0]*d(a,1)-V[m][u,1]*d(a,0))/(2*EPS[1,0])) for u,m,a in product(B,D,B)}
flux={(m,a,n,b):s.simplify(sum(BASE[m,u*2+v]*(-V[n][u,v]*d(a,b)+q(4,3)*EPS[a,v]*low[u,n,b]) for u,v in product(B,B))) for m,a,n,b in product(D,B,D,B)}
def turn(r,t,m,a,l,b):
 return (SPIN[r,t][a,b]*d(m,l)+d(r,m)*d(t,l)*d(a,b)-d(t,m)*d(r,l)*d(a,b))/2
def withT(m,r,t,a,l,b):
 return d(m,t)*d(r,l)*d(a,b)-d(r,t)*d(m,l)*d(a,b)+SPIN[m,r][a,b]*d(t,l)/2+SPIN[t,r][a,b]*d(m,l)/2-SPIN[t,m][a,b]*d(r,l)/2+turn(r,t,m,a,l,b)
def edge(l,r,n,b,m,Bb,orient):
 return -q(1,2)*(d(n,r)*flux[l,b,m,Bb]-d(l,r)*flux[n,b,m,Bb])+q(orient,4)*sum(s.LeviCivita(l,r,n,j)*flux[j,b,m,Bb] for j in D)
def closed(d0,n,b,l,a,m,Bb,orient):
 return sum(V[r][d0,a]*(withT(n,l,r,b,m,Bb)+edge(l,r,n,b,m,Bb,orient))-V[r][d0,b]*turn(n,r,l,a,m,Bb) for r in D)
def project(d0,u,v,m,Bb,orient):
 return s.simplify(sum(low[u,n,b]*low[v,l,a]*closed(d0,n,b,l,a,m,Bb,orient) for n,b,l,a in product(D,B,D,B) if low[u,n,b] and low[v,l,a]))
z={(d0,u,v,m,Bb):project(d0,u,v,m,Bb,1) for d0,u,v,m,Bb in product(B,B,B,D,B)}
assert all(val==s.simplify(-q(1,2)*BACK[u,v]*low[d0,m,Bb]) for (d0,u,v,m,Bb),val in z.items())
print("PASS exact standard scheme projected q-barJ-barJ trace: all",len(z),"entries, nonzero",sum(v!=0 for v in z.values()),"epsilon_plus coefficient -1/2; raw (0,1) component +1/2")
