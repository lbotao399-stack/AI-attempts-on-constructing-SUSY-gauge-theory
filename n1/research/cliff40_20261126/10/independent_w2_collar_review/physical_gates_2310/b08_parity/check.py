from fractions import Fraction as Q
for x in (Q(1),Q(2),Q(3,4),Q(1,8)):
    def f(t):return x**(18-t)-x**(t-18)
    j=(f(13)-f(11))/2
    assert j==-(x-1/x)*(x**6+x**-6)/2==(f(25)-f(23))/2
    assert (j==0)==(x==1)
print('PASS N36 actual derivative arm and AP reflection test')
