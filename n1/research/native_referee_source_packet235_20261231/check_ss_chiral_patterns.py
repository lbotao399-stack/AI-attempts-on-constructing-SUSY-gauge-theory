from collections import Counter
import sympy as S
plus={0,2,3}
minus={1,4,5}
def chiral_matchings(left):
    if not left:
        yield 1,()
        return
    a=left[0]
    for j,b in enumerate(left[1:],1):
        if (a in plus)==(b in plus):
            continue
        for s,tail in chiral_matchings(left[1:j]+left[j+1:]):
            yield (-1)**(j-1)*s,((a,b),)+tail
M=list(chiral_matchings(tuple(range(6))))
assert len(M)==6
expected={
 ((0,1),(2,4),(3,5)):-1,
 ((0,1),(2,5),(3,4)):1,
 ((0,4),(1,2),(3,5)):-1,
 ((0,4),(1,3),(2,5)):1,
 ((0,5),(1,2),(3,4)):1,
 ((0,5),(1,3),(2,4)):-1,
}
assert dict((p,s) for s,p in M)==expected
print('PASS six chiral pairings, exact ordered signs; 2 no-local + 4 local')
for s,p in M:
    c=0
    for j in range(3):
     for u in range(3):
      for v in range(3):
       colors=(j,j,u,u,v,v)
       c+=all(colors[a]==colors[b] for a,b in p)
    assert c==(9 if (0,1) in p else 3)
print('PASS exact color factor9 on no-local and3 on local (unique F-F match)')
# Outer barS (0) plus cannot have a local mate in B1 plus (2,3).
# Inner S (1) minus has a local spinor mate exactly in the four local patterns.
assert all(all(not(a==0 and b in (2,3)) for a,b in p) for s,p in M)
assert all(((0,1) in p) or sum(a==1 and b in (2,3) for a,b in p)==1 for _,p in M)
print('PASS f2 outer barS has no local B1 mate; f1 inner S local only for four patterns')
G={(i,j):S.Symbol(f'G{i}{j}') for i in (0,1) for j in (2,3)}
R={(i,j):S.Symbol(f'R{i}{j}') for i in (0,1) for j in (2,3)}
P=0
for sign,pairs in M:
    if (0,1) in pairs:
        continue
    outer=next(b for a,b in pairs if a==0)-2
    inner=next(b for a,b in pairs if a==1)-2
    rem=next((a-2,b-2) for a,b in pairs if a not in (0,1))
    P += 3*sign*R[inner,outer]*G[rem]
target=3*(-R[0,2]*G[1,3]-G[0,2]*R[1,3]+R[0,3]*G[1,2]+G[0,3]*R[1,2])
assert S.expand(P-target)==0
print('PASS all four local pattern signs assemble exact derivative of −G02 G13+G03 G12')
# The coefficient-level spinAnti theorem then substitutes R=16 sum t partial G.
t=S.symbols('t0:4')
D={(i,j,k):S.Symbol(f'D{i}{j}_{k}') for i in (0,1) for j in (2,3) for k in range(4)}
sub={R[i,j]:16*sum(t[k]*D[i,j,k] for k in range(4)) for i,j in R}
rhs=16*3*sum(t[k]*(-D[0,2,k]*G[1,3]-G[0,2]*D[1,3,k]+D[0,3,k]*G[1,2]+G[0,3]*D[1,2,k]) for k in range(4))
assert S.expand(P.subs(sub)-rhs)==0
print('PASS physical spinAnti 16 coefficient times actual B12 first derivative, no extra parity sign')
