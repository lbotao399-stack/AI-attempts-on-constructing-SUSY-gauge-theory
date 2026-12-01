"""Exact analytic-halo and physical mass-slope arithmetic at N42."""
from fractions import Fraction as Q
N=42; V=N**4; n=6*V; d=9*(V-1); Rc=Q(1,10**11); r=Rc/4
rho=Q(1,84); e=Q(1,100000)
assert Q(1,21)-rho==Q(1,28)
assert 8+Q(1,2592)+rho<9
assert 8*28*Rc<Q(1,2)
c=39045514125779280+6*V*(112+224**2)
h=(1-1764*Rc)*Q(4,441)
assert 6*(112+224**2)==301728 and 9*28==252
assert Q(4,3)*c/(1-c*(2*r)**2)*(r*r/2+2*r**3*56000+(d/h)*r**4/8)<Q(2,10**7)
assert 32*V**3<Q(81)*10**20
assert 2*(1+d/((1-8820*Rc)*Q(4,441)))<10**10
assert 2*4*3*3600*10**45<10**51
assert 14400*10**20*10**10<10**35
ec=204*e/(1-e)
ed=(84*e+2000*e)/(1-e)+(203+e)*84*e/(1-e)**2
assert ec<Q(3,1000) and ed<Q(1,5)
val=4*203*Q(3,1000)+2*Q(3,1000)**2
jet=4*(Q(1,5)*204+2000*Q(3,1000))
assert val<Q(2437,1000) and jet==Q(936,5)
assert Q("7957.9")-val>7955 and Q("8395.3")+val<8398
assert Q("740.8")+val<744 and 27503+jet<27700
assert 290000-jet>289800
assert Q(289800,42*8398)-Q(744*27700,42*7955**2)>Q(4,5)
assert -41+val<0<91-val
print("PASS: N42 complex mass halo, Cauchy derivative error <0.2, positive physical slope >0.8, exact endpoint sign budget")
