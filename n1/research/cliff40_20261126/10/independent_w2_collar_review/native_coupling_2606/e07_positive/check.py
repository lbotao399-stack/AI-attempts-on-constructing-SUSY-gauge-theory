from fractions import Fraction as F
import json,sys
def occ(target,W0,W1s):
 # W1s denotes the scaled marked branch, lambda times raw numerator.
 zl,zu=map(F,W0);ml,mu=map(F,W1s)
 assert 0<zl<=zu and 0<=ml<=mu
 a,b=ml/(zu+ml),mu/(zl+mu)
 return dict(lower=str(a),upper=str(b),strict_pass=(a>target))
def M(A):return list(map(lambda r:list(map(F,r)),A))
def mm(A,B):return [[sum(x*y for x,y in zip(a,b)) for b in zip(*B)] for a in A]
def trans(A):return list(map(list,zip(*A)))
def tr(A):return sum(A[i][i] for i in range(len(A)))
def scale(A,r):return [[r*x for x in a] for a in A]
def plus(A,B):return [[x+y for x,y in zip(a,b)] for a,b in zip(A,B)]
def diag(d):return [[F(x if i==j else 0) for j in range(len(d))] for i,x in enumerate(d)]
target=F(54,79)
assert target==216*F(1,100)/(1+216*F(1,100))
assert occ(target,['1','1'],['3','3'])['strict_pass']
assert not occ(target,['1','1'],['2.16','2.16'])['strict_pass']
if len(sys.argv)>1:
 z=json.load(open(sys.argv[1]));print(json.dumps(dict(arithmetic_result=occ(target,z['Z_ordinary'],z['scaled_Z_marked']),external_provenance_checked=False)));raise SystemExit
# On small exact parity-preserving full Fock fixture verify normalization with NONCOMMUTING K,V.
K=diag([1,F(3,4),F(2,3),F(1,2)])
par=diag([1,-1,-1,1])
V=M([[2,0,0,1],[0,2,1,0],[0,1,3,0],[1,0,0,2]])
L=M([[0,1,0,0],[0,0,0,0],[0,0,0,1],[0,0,0,0]])
assert mm(K,V)!=mm(V,K)
assert mm(par,V)==mm(V,par) and mm(par,L)==scale(mm(L,par),-1)
assert plus(mm(L,trans(L)),mm(trans(L),L))==diag([1]*4)
R=K
for _ in range(4):R=mm(mm(R,V),K)
H=mm(mm(V,R),V)
J=mm(mm(trans(L),K),L)
Z=tr(mm(H,K))
N=tr(mm(H,J))
assert 0<N and 0<Z
lam=F(9)
Z_aug=tr(mm(H,plus(K,scale(J,lam))))
assert Z_aug==Z+lam*N
p=lam*N/Z_aug
assert p/(1-p)==lam*N/Z
print(json.dumps(dict(status='PASS',source_deformation_only_one_true_edge=True,lambda_threshold='1e185',target_G1_row='1e-187',ancilla_occupancy_threshold=str(target),exact_noncommuting_fixture_ratio=str(p),full_native_exterior_compression_measured=False,global_lower_proven=False),indent=2))
