from fractions import Fraction as F
def pf(a,b,d,h):
    return a*(-a)-(-b)*(-d)+(-h)*(-h)
for b,d,h,a in ((2,3,1,2),(3,4,-1,0),(2,4,1,-3)):
    det=b*d-h*h
    assert det>0 and pf(0,b,d,h)==-det
    ratio=F(pf(a,b,d,h),pf(0,b,d,h))
    for k in (F(1,10),F(1,8),F(2,13)):
        # L^dagger|0>=|0>+a/(2*k)|12>; D weights det B and (2*k)^2.
        ordered=det+(2*k)**2*(a/(2*k))**2
        assert ordered==det*ratio==det+a*a
        if a: assert 2*h*a or (b-d)*a
print("PASS exact two-mode Pfaffian and ordered Fock product")
