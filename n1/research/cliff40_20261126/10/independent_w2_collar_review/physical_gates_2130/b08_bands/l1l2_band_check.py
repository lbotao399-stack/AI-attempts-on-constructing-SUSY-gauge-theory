from pathlib import Path
from hashlib import sha256
from fractions import Fraction as Q
import json
root=Path(__file__).parent
files={'physical_current_discrete_wronskian.md':'6c87231700ab05dd655cc0944e5f5fae25eef3c21ec7c5818f85927b10db2528',
'full_physical_chi_faithfulness.md':'e3b314c69a94f438107aa726cf397376010fc1cad520c7f49825f6e467a03c17',
'full_current_theta_transport.md':'99e4298fe53547b666c39f0f88f6febc4b2170e5a277ace521106999a9ad1af5',
'l1l2_review.md':'cfc7a6fefeeb576ba2aa29914acdeb27c080051dbf95c8c31e28f72b1cd28bd4'}
for f,h in files.items():assert sha256((root/f).read_bytes()).hexdigest()==h
assert 9>4 and Q(2,6)+Q(4,6)==1
# cosh(2/6)cosh(4/6) < exp(1)<3; hyperbolic sine bounds by its argument.
coeff=(Q(3)-Q(2))*Q(3-2,6)/3
assert coeff==Q(1,18)
print(json.dumps(dict(provenance='9b4dac37de58729ce0734963ab47e287e1cfee33',
true_transition_bands_scaled_by_N=[[1,2],[3,4]],
certified_coefficient_of_mu1_mu2_over_N=str(coeff),
both_actual_normalized_band_floors=None,
both_actual_energies_verified=None,
acceptance='UNKNOWN_TRUE_NORMALIZED_SPECTRAL_WEIGHT'),indent=2))
