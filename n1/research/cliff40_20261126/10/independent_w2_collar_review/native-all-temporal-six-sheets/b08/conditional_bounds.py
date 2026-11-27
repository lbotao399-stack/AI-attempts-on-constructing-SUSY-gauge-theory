from fractions import Fraction as F
eff=F(959,10**6); drow=F(834,10**6); kc=F(208,100)
# exact conditioned block C from free resolvent norm, using all-other defect
assert kc/(1+kc*eff)>F(2065,1000)
edge=F(18962,10**6)+drow
rp=kc*edge
single=4*kc*eff
joint=2*single+F(16)*kc**2*edge*edge/(4*(1-rp))
# e^x <=1/(1-x), conservative rigorous for x in (0,1)
assert 1/(1-2*single)<F(106,100)
assert 1/(1-2*joint)<F(110,100)
assert F(378,1000)**2*F(110,100)<F(16,100)
print('single/pair native full-conditional log caps',float(single),float(joint))
