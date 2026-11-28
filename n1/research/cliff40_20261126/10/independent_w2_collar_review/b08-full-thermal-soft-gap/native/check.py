from fractions import Fraction as Q
V=36**4; H=Q(1,256)
E=Q(545*V+4,2**44*V)
assert 4*2592*216*48*E<H
for ep in (Q(1,64),Q(1,2**40)):
 assert 12*ep**2+2*ep+24*ep**3<3*ep
assert H*H*Q(1,64)==Q(1,2**22)
assert H*H*Q(1,2**40)==Q(1,2**56)
assert 3*H*H*Q(1,2**40)<Q(1,2**54)
print("Original low-gap transverse signed P omission <2^-56 (gap 2^-40), or <2^-22 (gap 1/64)")
print("Full original P omission incl all low-high pairings <2^-54 at gap 2^-40")
