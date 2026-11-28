from fractions import Fraction as Q
r=Q(1,64)
assert 13*(32/r)*(128/r)**12 < 2**171
gap = 1-r*r/2-(1-Q(1,4)**2/2+Q(1,4)**4/24)
assert gap>Q(1,40)
assert 12*1547934105600 > 2**43
# exp(-x) < 2^-x for x>0; integer power budget remains.
assert Q(2**38,40) - 173 > 2**32
print("exact original hot-staple marked tail: < 2^-4294967296 each, union < 2^-4294967295")
print("degree 4 quaternion / degree 6 radial / 13 interpolation nodes / 9 two-history zonal projectors")
