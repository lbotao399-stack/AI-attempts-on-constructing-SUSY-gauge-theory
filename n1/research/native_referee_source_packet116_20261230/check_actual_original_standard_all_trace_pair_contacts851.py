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

EPSP=BACK[:2,:2]
SP0={(a,b):(G[a]*G[b]-G[b]*G[a])[:2,:2]/4 for a,b in product(D,repeat=2)}
low0={(v,m,a):s.simplify((V[m][0,v]*d(a,1)-V[m][1,v]*d(a,0))/(2*EPSP[1,0])) for v,m,a in product(B,D,B)}
flux0={(m,a,n,b):s.simplify(sum(BASE[m,u*2+v]*(V[n][u,v]*d(a,b)-q(4,3)*EPSP[a,u]*low0[v,n,b]) for u,v in product(B,B))) for m,a,n,b in product(D,B,D,B)}
def turn0(r,t,m,a,l,b):
 return (SP0[r,t][a,b]*d(m,l)+d(r,m)*d(t,l)*d(a,b)-d(t,m)*d(r,l)*d(a,b))/2
def withT0(m,r,t,a,l,b):
 return d(m,t)*d(r,l)*d(a,b)-d(r,t)*d(m,l)*d(a,b)+SP0[m,r][a,b]*d(t,l)/2+SP0[t,r][a,b]*d(m,l)/2-SP0[t,m][a,b]*d(r,l)/2+turn0(r,t,m,a,l,b)
def edge0(l,r,n,b,m,Bb):
 return -q(1,2)*(d(n,r)*flux0[l,b,m,Bb]-d(l,r)*flux0[n,b,m,Bb])+q(1,4)*sum(s.LeviCivita(l,r,n,j)*flux0[j,b,m,Bb] for j in D)
def ft0(l,r,n,b,m,Bb):
 return -(SP0[l,n][b,Bb]*d(r,m)+SP0[r,n][b,Bb]*d(l,m))/2
def pair(l,n,b,dot,S):
 return (V[l][b,dot]*d(n,S)-V[n][b,dot]*d(l,S))/2
def mixed(a,n,b,l,dot,m,Bb):
 return sum(V[r][a,dot]*(withT0(n,l,r,b,m,Bb)-ft0(l,r,n,b,m,Bb))-V[r][b,dot]*(ft0(l,r,n,a,m,Bb)+edge0(l,r,n,a,m,Bb)) for r in D)+sum(pair(l,n,b,dot,S)*flux0[S,a,m,Bb] for S in D)+q(1,4)*(V[l][a,dot]*d(n,m)*d(b,Bb)+V[l][b,dot]*d(n,m)*d(a,Bb))
def projectmixed(a,dot,c,m,Bb):
 return s.simplify(sum(low0[dot,n,b]*low[c,l,e]*mixed(a,n,b,l,e,m,Bb) for n,b,l,e in product(D,B,D,B) if low0[dot,n,b] and low[c,l,e]))
z=[]; basis=[]
for a,dot,c,m,Bb in product(B,B,B,D,B):
 z.append(projectmixed(a,dot,c,m,Bb))
 basis.append([q(1,2)*(V[m][a,dot]*d(c,Bb)+V[m][c,dot]*d(a,Bb)),EPSP[a,c]*low0[dot,m,Bb]])

assert all(val==row[1] for row,val in zip(basis,z))
print("PASS exact standard q-barLambda-Lambda order: 64 entries, pure trace epsilon_plus coefficient +1, symmetric current coefficient 0")
def edgeplus(l,r,n,b,m,Bb):
 return q(1,2)*(d(n,r)*flux0[l,b,m,Bb]-d(l,r)*flux0[n,b,m,Bb])+q(1,4)*sum(s.LeviCivita(l,r,n,j)*flux0[j,b,m,Bb] for j in D)
def closedeq1(d0,n,b,l,a,m,Bb):
 return sum(V[r][a,d0]*(withT0(n,l,r,b,m,Bb)+edgeplus(l,r,n,b,m,Bb))-V[r][b,d0]*turn0(n,r,l,a,m,Bb) for r in D)
def projeq1(d0,u,v,m,Bb):
 return s.simplify(sum(low0[u,n,b]*low0[v,l,a]*closedeq1(d0,n,b,l,a,m,Bb) for n,b,l,a in product(D,B,D,B) if low0[u,n,b] and low0[v,l,a]))
z1={(d0,u,v,m,Bb):projeq1(d0,u,v,m,Bb) for d0,u,v,m,Bb in product(B,B,B,D,B)}
ratios1={s.simplify(val/(EPS[u,v]*low0[d0,m,Bb])) for (d0,u,v,m,Bb),val in z1.items() if EPS[u,v]*low0[d0,m,Bb]}
assert all(val==s.simplify(-q(1,2)*EPS[u,v]*low0[d0,m,Bb]) for (d0,u,v,m,Bb),val in z1.items())
print("PASS exact qbar-barLambda-barLambda: 64 entries, epsilon_minus coefficient -1/2")
def edge1plus(l,r,n,b,m,Bb):
 return q(1,2)*(d(n,r)*flux[l,b,m,Bb]-d(l,r)*flux[n,b,m,Bb])+q(1,4)*sum(s.LeviCivita(l,r,n,j)*flux[j,b,m,Bb] for j in D)
def ft1(l,r,n,b,m,Bb):
 return -(SPIN[l,n][b,Bb]*d(r,m)+SPIN[r,n][b,Bb]*d(l,m))/2
def pair1(n,l,b,dot,S):
 return (V[n][dot,b]*d(l,S)-V[l][dot,b]*d(n,S))/2
def mixed1(a,n,b,l,dot,m,Bb):
 return sum(V[r][dot,a]*(withT(n,l,r,b,m,Bb)-ft1(l,r,n,b,m,Bb))-V[r][dot,b]*(ft1(l,r,n,a,m,Bb)+edge1plus(l,r,n,a,m,Bb)) for r in D)+sum(pair1(n,l,b,dot,S)*flux[S,a,m,Bb] for S in D)+q(1,4)*(V[l][dot,a]*d(n,m)*d(b,Bb)+V[l][dot,b]*d(n,m)*d(a,Bb))
def projmixed1(a,u,v,m,Bb):
 return s.simplify(sum(low[u,n,b]*low0[v,l,e]*mixed1(a,n,b,l,e,m,Bb) for n,b,l,e in product(D,B,D,B) if low[u,n,b] and low0[v,l,e]))
z2=[]; basis2=[]
for a,u,v,m,Bb in product(B,B,B,D,B):
 z2.append(projmixed1(a,u,v,m,Bb))
 basis2.append([q(1,2)*(V[m][u,a]*d(v,Bb)+V[m][u,v]*d(a,Bb)),EPS[a,v]*low[u,m,Bb]])
coeff=s.linsolve([sum(x*y for x,y in zip(row,s.symbols('A B')))-v for row,v in zip(basis2,z2)],s.symbols('A B'))
assert all(val==row[1] for row,val in zip(basis2,z2))
print("PASS exact qbar-Lambda-barLambda order: 64 entries, pure trace epsilon_minus coefficient +1, symmetric current coefficient 0")

z0={(d0,u,v,m,Bb):project(d0,u,v,m,Bb,1) for d0,u,v,m,Bb in product(B,B,B,D,B)}
assert all(val==s.simplify(-q(1,2)*BACK[u,v]*low[d0,m,Bb]) for (d0,u,v,m,Bb),val in z0.items())
print("PASS exact q-Lambda-Lambda: 64 entries, epsilon_plus coefficient -1/2")
