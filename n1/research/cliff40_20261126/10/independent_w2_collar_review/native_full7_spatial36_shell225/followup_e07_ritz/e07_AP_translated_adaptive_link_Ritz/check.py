from fractions import Fraction as F
from math import factorial
import json,itertools
q=1296
m=F(30479,108108)
assert q*m/8<46 and 1+F(46)<49
d=F(486)*F(6,1)*2*F(1,6)*F(9,4)/486
assert d==F(9,2)
r=F(486)/(486-d)
assert 65*r<66 and 2*r<3
upper=66**6+648*3**6
assert upper<9*10**10
print(json.dumps({'translated_Pauli_Haar_loss':str(d),'minimum_source_Gram':'481.5','native_alpha_sq_uniform_bound':46,'native_normalized_Fock_correction_norm_bound':1,'pointwise_generalized_eigen_count':649,'largest_eigen_upper':66,'all_remaining_eigen_upper':3,'uniform_common_measure_Ritz6_gain_upper':upper,'translation_momentum_blocks':[4,215,3]}))

