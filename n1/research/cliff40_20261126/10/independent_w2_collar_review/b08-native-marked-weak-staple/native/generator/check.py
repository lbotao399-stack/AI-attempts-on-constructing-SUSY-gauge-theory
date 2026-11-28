from fractions import Fraction as Q
from json import dumps
N=36;V=N**4;R=Q(1,2**40);s=Q(1,2**50);r=Q(1,2**46)
b=15*1547934105600
assert b<2**45 and 5*r<R/2
assert 12*V*18*48*R<Q(1,2) and 18*48*R<Q(1,2)
assert 2*R/(1-R)<3*R and 2*s<r and Q(1,1)/(1-s/2)-1<2*s
assert 6*(1+R)**4/(2*(1-R)**4)<4
assert 4*16**2*216*36*2<2**26 and 24*V*(2**101+b*4*2**50)<2**129
assert all(Q(v,2**128)>Q(1,2**64)for v in [24145889413382475203,64615512845141656216])
d=Q(1,2**720)
assert 8*V*4*2**619*d<Q(1,2**75)
assert Q(1,2**64)-Q(1,2**75)>Q(1,2**65) and b*96*V*d*d<Q(1,2)
print(dumps(dict(N=N,V=V,fixed_endpoints=['-1/2592','1/2592'],
 exact_negative_weighted_lower_exponent=2165*8*V+66,zero_total_generator_integral=True,
 scope='full original weighted generator signed part, not K_P endpoint sign'),sort_keys=True))
