from fractions import Fraction as F
print("channel cap",1412*10**7)
raw_mark_exp=5062
bad_Haar_exp=14770
Z_abs_exp=9224
Z_signed_exp=9225
assert bad_Haar_exp-raw_mark_exp-Z_abs_exp==484
assert bad_Haar_exp-raw_mark_exp-Z_signed_exp==483
assert 5184-1296==3888>1
# The reciprocal first moment at zero uses the rare-event tail exponent >1.
print("deterministic biases: absolute <10^-484, signed <10^-483; direct zero mass inverse tail exponent 3888")
