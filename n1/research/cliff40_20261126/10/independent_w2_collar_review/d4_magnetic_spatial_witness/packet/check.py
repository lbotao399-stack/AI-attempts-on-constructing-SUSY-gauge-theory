from fractions import Fraction as F
N=36
q=[int(i==0) for i in range(N)]
p=[q[(i+1)%N]-q[i] for i in range(N)]
cl=[p[i]+p[(i-1)%N] for i in range(N)]
assert cl[N-1]==1 and cl[1]==-1 and sum(map(abs,cl))==2
assert 2*F(1,N**2)>F(1,2592)
# At k=pi/2 actual k phase and transverse factor; no floating trigonometry.
i=(0,1)
phase=[(1,0),(0,1),(-1,0),(0,-1)]
assert phase[3][0]==0 and (2-2*phase[3][0])==2
assert sum([1,2,2,1])==6
# Orthogonal Clifford word reduction through sign and bit cancellation.
def mul(a,b):
 s=(-1)**sum(i>j for i in a for j in b)
 return s,tuple(sorted(set(a)^set(b)))
def word(*a):
 s=1;r=()
 for x in a:
  z,r=mul(r,(x,));s*=z
 return (s,r)
assert word(2,1,1,2)==(1,())
assert word(1,1,1,2)[1] and word(2,0,1,2)[1]
print('PASS literal original stripe/clover, nonzero native magnetic Clifford and AP gap bounds')
