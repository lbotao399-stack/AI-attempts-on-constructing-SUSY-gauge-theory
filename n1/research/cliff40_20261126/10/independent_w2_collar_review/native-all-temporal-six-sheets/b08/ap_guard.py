from fractions import Fraction as F
p=F(3141592653589793,10**15)/36
eta=F(1,20155392)
aa=p*p/2-p**4/24
lower=(aa-aa**2/2)/2-eta
assert lower>F(1898,10**6)
print('injective paired bad-good physical 2x2 AP coercivity (incl m−)',float(lower))
alpha=F(1,60)
x=alpha/36
aa=x*x/2-x**4/24
margin=(aa-aa**2/2)/2-eta
assert margin>F(39,10**10)
sl=alpha-alpha**3/6;su=sl+alpha**5/120
pl,pu=F(3141592653589793,10**15),F(3141592653589794,10**15)
lo=1-(alpha+su)/pl;hi=1-(alpha+sl)/pu
good=36**3//2
assert lo**good>F(1,10**109) and hi**good<F(1,10**107)
print('reference Haar mass alternating good columns:',float(lo**good),float(hi**good),'AP margin',float(margin))
