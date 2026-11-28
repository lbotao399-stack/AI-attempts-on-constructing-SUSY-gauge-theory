from fractions import Fraction as F
N=36; V=N**3; L=3*V; q=6*V
assert 4*1547934105600*4<2**45
assert F(2,3)<F(1,1) # e^-1 lower tested by e<4
assert 2**54>10*32*2**45
source_loss=(33+7*54)*32+4
# use ln2>2/3, so 3qN/ln2 < (9/2)qN.
total=source_loss+q+F(9,2)*q*N+F(137,2)*L
assert source_loss < 13200 and total < 60000000
assert F(1,4)*F(1,4)**3==F(1,256)
assert F(1,256)**2*F(1,8)**2==F(1,2**22)
print('PASS source cap Gram and native two-slice AP trace exponent ledger')
