"""Elementary quantitative comparison for product Haar and finite pure Wilson tilt."""
from decimal import Decimal as D, localcontext
from fractions import Fraction as F
with localcontext() as c:
    c.prec=95
    pi=D("3.14159265358979323846264338327950288419716939937510582097494459230781640628620899862803482534")
    target=(D(4)*6545663)**-6
    Wilson_C=3*pi**3*(D("0.5").exp())/8
    print("edge-disjoint animal sufficient p:",target)
    print("Wilson conditional max-density coefficient C:",Wilson_C)
    for delta,low,high in [("8e-10","2.7162e-29","2.7163e-29"),
                           ("2.668113e-7","1.0e-21","1.01e-21")]:
        x=D(delta)/2
        # g=(4/pi) integral t^2/sqrt(1-t^2) from 0 to x.
        term=D(1)
        g=D(0)
        for j in range(5):
            g+=term*x**(2*j+3)/(2*j+3)
            term*=D(2*j+1)/D(2*j+2)
        g*=4/pi
        lower=4*x**3/(3*pi)
        upper=lower/(1-x*x).sqrt()
        assert D(low) < lower < g < upper < D(high)
        tau_bound=((1-target)/(Wilson_C*upper))**(D(2)/3)
        print("adjoint cap:",delta)
        print("  Haar good mass interval:",format(lower,'.30E'),format(upper,'.30E'))
        print("  Haar good mass:",format(g,'.25E'))
        print("  required upper density ratio, at least:",format((1-target)/upper,'.16E'))
        print("  necessary beta from normalized conditional upper bound:",format(tau_bound/6,'.16E'))
# Coarse rational certificate independent of high-precision transcendental displays:
# pi>3, sqrt(1-x^2)>99/100, and C<20 imply g<3e-29 and C*g<6e-28.
# If beta<=2e17 then max(1,6beta)^1.5 < 1.32e27 using sqrt(1.2)<11/10.
assert F(4,1)*F(4,10**10)**3*100/(3*3*99)<F(3,10**29)
assert F(6,10**28)*F(132,100)*10**27<F(4,5)
print("rational obstruction: beta <= 2e17 implies conditional good probability < 4/5")
# Current radius: use pi>3.14 and sqrt(1-x^2)>0.999 to bound g<1.1e-21.
assert F(4,1)*F(2668113,2*10**13)**3/(3*F(314,100)*F(999,1000))<F(11,10**22)
# For beta<=1e12, sqrt(max(1,6beta))<2.5e6 gives conditional good <0.33.
assert 20*F(11,10**22)*6*10**12*25*10**5==F(33,100)
print("rational obstruction: current cap and beta <= 1e12 imply conditional good probability < 0.33")
