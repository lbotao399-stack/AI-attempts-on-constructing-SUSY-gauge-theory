"""Exact finite placement/force sign fixture. No assertion that this matrix
fixture is the native Wilson transfer or that it proves a charged gap."""
from pathlib import Path
from hashlib import sha1
from itertools import product
import sympy as S
Q=S.Rational
here=Path(__file__).resolve().parent
scope=Path('n1/research/november_d06_rotation_recovery_20261203')
root=here.parents[2] if here.name==scope.name else here.parent/'r137_leads/replay_repo'
pins={
'electric_candidate115.md':'7fdc2384262321fa4505acdc919eee24a08baf0c',
'physical_tangent135.md':'5ce06f93e14920da28523e5bf823a72d3ac6d4fa',
'sandwich117.md':'e91501096e72978cbbaed5c09857360d7c7a5d45',
'original_electric_spin_exponential_moments.md':'e51c0833e60f793290b59e3047ee3a8de7168916',
'haar_ball_wilson_graphs.md':'be4e1b97b58210697fd03a5f1034b26dd486e17d',
'ward127.md':'b2632951aa62365ef79267b0f9095ae3464ac8be'}
for p,h in pins.items():
    b=(root/scope/p).read_bytes()
    assert sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==h,p

cnt={'pins':len(pins),'opposite_placements':0,'complete_mark':0,'spectral_recurrences':0,'strict_signs':0,'fixed_profile_prices':0}
u=[(1,0,0,0),(0,1,0,0),(-1,0,0,0),(0,-1,0,0)]
M=[S.diag(*[v[a] for v in u]) for a in range(4)]
I=S.eye(4); zero=S.zeros(4)
assert sum((m*m for m in M),zero)==I
for a in range(4,9):
    # Circulant electric kernel and nonconstant diagonal J commute with
    # the quaternion multiplication, not each other.
    line=[Q(a),Q(1,3),Q(1,5),Q(1,3)]
    k=S.Matrix(4,4,lambda i,j:line[(j-i)%4])
    K=k*k
    assert K==K.T and all(k[:n,:n].det()>0 for n in range(1,5))
    dot=S.Matrix(4,4,lambda i,j:sum(x*y for x,y in zip(u[i],u[j])))
    mark=K.multiply_elementwise(dot); b=K.inv()*mark
    assert b*K==K*b
    assert mark==sum((m*K*m for m in M),zero)
    for js in ([1,2,3,4],[3,1,2,1],[4,2,3,5]):
        J=S.diag(*js);Y=J*k;X=Y.T*Y;T=Y*Y.T
        assert X!=T
        B=sum((m*T*m for m in M),zero)
        assert B==J*K*b*J and Y.T*B*Y==X*b*X
        cnt['complete_mark']+=1
        for m in M:
            D=(k.inv()*m*k-k*m*k.inv())/2
            assert D.T==-D
            assert m*T-T*m==2*Y*D*Y.T
            cnt['opposite_placements']+=1

# Separate exact finite spectral fixture with M evaluated in a rational
# eigenframe of site T, arbitrary positive eigenvalues, strict and tied.
R=S.eye(4)
def rot(i,j,c,s):
    A=S.eye(4);A[i,i]=A[j,j]=c;A[i,j]=-s;A[j,i]=s;return A
R=rot(0,1,Q(3,5),Q(4,5))*rot(1,2,Q(5,13),Q(12,13))*rot(2,3,Q(8,17),Q(15,17))
Z=[R.T*m*R for m in M]
assert sum((m*m for m in Z),zero)==I
for d in ([4,3,2,1],[5,3,4,2],[3,3,1,4],[7,4,2,2]):
  for i,j in product(range(4),repeat=2):
    c=(Q(d[i],d[j])+Q(d[j],d[i]))/2
    G=[];F=[]
    for s in range(10):
        g=S.Integer(0);f=S.Integer(0)
        for m in Z:
            for l in range(4):
                qi=Q(d[l],d[i])**2;qj=Q(d[l],d[j])**2
                z=Q(d[l]**2,d[i]*d[j]);p=m[l,j]*m[l,i]
                g+=z**s*p
                f+=z**s*p*(1-qi)*(1-qj)/(4*z)
        G.append(g);F.append(f)
    assert G[0]==int(i==j)
    for s in range(1,9):
        assert 4*F[s]==G[s-1]-2*c*G[s]+G[s+1]
        cnt['spectral_recurrences']+=1
    for L in range(1,9):
        w=[S.Integer(1),S.Integer(1)]
        for s in range(1,L+1):w.append(2*c*w[s]-w[s-1])
        rim=w[L+1]*G[L]-w[L]*G[L+1]
        total=4*sum(w[s]*F[s] for s in range(1,L+1))+rim
        assert total==G[0]-G[1]
        if d[i]!=d[j]:
            assert -Q(3,8)*c*G[1]==Q(3,2)*c*sum(w[s]*F[s] for s in range(1,L+1))+Q(3,8)*c*rim
            cnt['strict_signs']+=1
        if c==1:
            assert all(x==1 for x in w)
            cnt['fixed_profile_prices']+=1
# Symmetric spread identity and tail/first-moment contribution.
cnt['spread']=0
for q in (Q(a,b) for a in range(1,12) for b in range(1,10)):
    v=(1-q)**2/q
    assert v==q+1/q-2 and 1/q-1==1-q+v
    for l in [Q(1,2),Q(1,4),Q(1,8)]:
        if q<=l: assert v>=l+1/l-2
        cnt['spread']+=1
print('PASS',cnt)
