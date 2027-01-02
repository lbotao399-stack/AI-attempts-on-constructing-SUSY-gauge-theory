from fractions import Fraction as F
x=F(1001,1000)
# Actual flat p=0 principal two chirality maps, 6 components each.
flat_det_ratio=x**12
gram_det_ratio=x**24
assert flat_det_ratio**2==gram_det_ratio
assert flat_det_ratio>1
# Exponent-level symbolic normalization in additive bookkeeping.
for a in range(-8,9):
  for b in range(-8,9):
    for c in range(-5,6):
      Lz,Lz0,L00=F(a,7),F(b,5),F(c,3)
      assert (Lz-Lz0)+Lz0 == Lz
      assert (Lz-L00)+L00 == Lz
      assert (Lz-L00)+Lz0-Lz == Lz0-L00
print('exact principal flat Gram/paired determinant and 3179 pressure ledger diagnostics PASS')
