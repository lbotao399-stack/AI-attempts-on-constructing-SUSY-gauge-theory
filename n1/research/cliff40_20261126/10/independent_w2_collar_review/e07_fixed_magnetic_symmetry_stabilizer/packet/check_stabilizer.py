from itertools import permutations,product
N=36
ordered=[(e,d) for e,d in product((1,-1),range(N)) if d==0 and (12*e+d)%N==12]
swap=[(e,d) for e,d in product((1,-1),range(N)) if d==12 and (12*e+d)%N==0]
assert ordered==[(1,0)] and swap==[(-1,12)]
assert len(list(product(permutations(range(3)),product((-1,1),repeat=3))))==48
# Algebraic Clifford check: S=i gamma5 gamma_k has S²=1 and conjugates gamma_k by -1 only.
# Use gamma5 = gamma0 gamma1 gamma2 gamma3, then remove gamma_k by orthogonal-product reduction.
def mul(a,b):
 return((-1)**sum(i>j for i in a for j in b),tuple(sorted(set(a)^set(b))))
for k in (1,2,3):
 s,A=mul((0,1,2,3),(k,))
 assert mul(A,A)==(-1,())
 for j in range(4):
  p,B=mul(A,(j,));q,C=mul(B,A)
  assert C==(j,) and -p*q==(-1 if j==k else 1)
print('PASS exact ordered time stabilizer, 48 spatial isometries and physical reflection Clifford action')
