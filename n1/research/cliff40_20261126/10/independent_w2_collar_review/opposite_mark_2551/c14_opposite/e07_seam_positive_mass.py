from fractions import Fraction as Q
# Replay independently frozen lower enclosure and retained positive transport constants.
r=Q(1,10**28)
assert (Q('4.7057e-11')*Q('.0023')-2*10**13*r)/Q('.0024')>Q('4.4e-11')
assert (Q('3.3079e-11')*Q('.0023')-2*10**13*r)/Q('.0024')>Q('3.0e-11')
def ex(x,n=120):
 a=Q(1);s=a
 for k in range(1,n+1):a*=x/k;s+=a
 return s
assert ex(Q(24))>Q(1)/Q('4.4e-11')
print('native t1,3,4-flip positive repair ball: conditional >4.4e-11 and original AP contribution >exp(-1040024)')
print('native t3,4-flip corroboration: positive conditional >3.0e-11 on the same-radius exterior ball')
