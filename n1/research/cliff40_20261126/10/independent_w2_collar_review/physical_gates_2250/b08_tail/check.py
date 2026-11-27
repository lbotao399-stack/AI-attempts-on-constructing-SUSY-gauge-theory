from fractions import Fraction as F
eta=F(1,41472);k=1/(8-2*eta);q=1296
assert q*(2*k/(1-6*k)-1)<1
assert 5184+3*q+1<9100
assert 1296+4*648<3900 # log 2<1, log30<4
j=32769
assert F(12,j)<F(1,2048)
# One-link j^2 penalty and geometric series bounded by e^32, log(2048)>7.
assert 2*(j+1)**2 < 2**32
assert 7*j-32>220000
assert 3900+9100+20-109995+5*(9100+20)+10 < -50000
# Coarse finite lower from exact vacuum Haar expression exceeds 1 uniformly.
# r<.751, Z(8)>1+8+64/3>30 and 1-r²>2/5.
assert 6*k<F(751,1000) and 1-(6*k)**2>F(2,5)
assert F(2,5)**108*30**54>1
print('PASS original coefficient/norm caps and explicit J=32768 (infeasible dense) AP trace tail recipe')
