from fractions import Fraction as F
def cumul(atoms):
    z=sum(a for a,x in atoms)
    e=lambda fn:sum(a*fn(*x) for a,x in atoms)/z
    g=e(lambda g,s,t:g); s=e(lambda g,s,t:s); t=e(lambda g,s,t:t)
    return e(lambda x,y,z:(x-g)*(y-s)*(z-t))
for L in map(F,(2,10,256)):
    B=[(L,(1,1,1)),(-L,(0,1,1))]
    H=[(F(1),(0,0,0))]
    assert sum(w for w,x in B)==0 and cumul(H+B)==L
    assert cumul(H+ [(-a,x) for a,x in B])==-L
    assert cumul([(L+1,(1,1,1)),(-L,(0,0,0))])==(L+1)*(-L)*(-1-2*L)
# Signed perturbation telescope with actual nonempty Jordan pieces.
H=[(F(3,2),(1,F(1,3),1)),(-F(1,2),(0,1,-1))]
B=[(F(1,100),(1,-1,1)),(-F(1,80),(F(1,2),0,1))]
A=sum(abs(w) for w,x in H); Z=abs(sum(w for w,x in H)); T=sum(abs(w) for w,x in B)
d=Z-T; R=(A+T)/d; delta=T*(1+A/Z)/d
assert abs(cumul(H+B)-cumul(H))<=delta*(1+6*R+6*R*R)
print("PASS signed raw zero-leakage obstruction, cubic denominator inflation, signed perturbation budget")

