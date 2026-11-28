from pathlib import Path
p=Path(__file__).resolve().parent/'verify_native_spin_reality.py'
exec(compile(p.read_bytes(),str(p),'exec'))
# a=j0, b=k3, c=j1, d=k2 in bracket order. Canonical order j0,j1,k2,k3 (even).
q=((1,0),(2,3),(1,1),(2,2))
perm=tuple(sorted(range(4),key=lambda i:q[i]))
assert perm==(0,2,3,1) and sum(perm[i]>perm[j] for i in range(4) for j in range(i+1,4))%2==0
def bspin(q):
 c,i=q
 j=next(j for j in range(4) if B[i][j])
 return ((c,j),B[i][j])
a,b,c,d0=q
assert (bspin(a),bspin(b),bspin(c),bspin(d0))==((c,1),(d0,1),(a,-1),(b,-1))
# Actual C spin rows: A_ac=+S_j1,j1, A_bd=-S_k2,k2.
assert C[a[1]][c[1]]==-1 and C[b[1]][d0[1]]==1
# Conservative algebra control, not a native-ensemble claim: even a real positive S commuting with
# B and gamma5 and giving skew A has no constraint on covariance of complementary chiral sectors.
for eps in (-1,1):
 Sac=F(1,2)+eps*F(1,4); Sbd=F(1,2)-eps*F(1,4)
 T=tuple(tuple((Sac if i<2 else Sbd) if i==j else 0 for j in range(4)) for i in range(4))
 A=tuple(tuple(-x for x in r) for r in mult(C,T))
 assert mult(mult(B,conj(A)),tr(B))==A
 assert all(A[i][j]==-A[j][i] for i in range(4) for j in range(4))
 assert all(F(0)<T[i][i]<1 for i in range(4))
 assert ((Sac-F(1,2))*(Sbd-F(1,2)))==-F(1,16)
# Count original quartet signs by j-centred reflection.
sg=lambda t:(-1,1,-1)[t[0]]
assert [(sg(q[i])*sg(q[j])) for i,j in [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]]==[-1,1,-1,-1,1,-1]
print('PASS actual canonical index order, two conjugate odd pairings, two complementary real diagonal blocks')
print('PASS native reality and colour parity alone cannot bound cross-chiral covariance; algebra control −1/16')
