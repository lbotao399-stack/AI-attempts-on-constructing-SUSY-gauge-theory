"""Recursion on ordered action blocks and the two-equation determinant."""
from mixing import gamma, C, chi, s

def transfer(terms, j):
    out = {}
    for blocks, sign in terms.items():
        out[blocks+((j+1,),)]=sign
        degree = 0
        for h,b in enumerate(blocks):
            new = blocks[:h]+(b+(j+1,),)+blocks[h+1:]
            assert new not in out
            out[new] = sign*(-1)**(j+1+degree)
            degree += len(b)
    return out

terms={():1}
for j,size in enumerate((1,2,5,15,52,203,877,4140)):
    terms=transfer(terms,j)
    assert len(terms)==size
    if j==2:
        assert terms=={((1,),(2,),(3,)):1,((1,2),(3,)):1,((1,3),(2,)):-1,
                       ((1,),(2,3)):1,((1,2,3),):-1}
for p in range(2,64):
    for q in range(p%2,p+3,2):
        assert 2+2*(p//2)-p+3*q>=2
J=-C*chi
u=s.Matrix([1,0,0,-s.I])
# Use a nonzero negative gamma_1 eigenvector.
u=(s.eye(4)-gamma[0])*u
assert u.norm()!=0
u=u/u.norm()
v=gamma[3]*u
assert v==gamma[0]*gamma[3]*u
w=J*u.conjugate()
z=J*v.conjugate()
for g in gamma:
    F=s.Matrix.vstack(z.H,v.H)*g*s.Matrix.hstack(u,w)
    assert -F.det()==abs(F[1,0])**2+abs(F[1,1])**2
    if g==gamma[3]:
        assert -F.det()==1
print("ordered: Bell counts through eight, third order signs, four spin determinants")
