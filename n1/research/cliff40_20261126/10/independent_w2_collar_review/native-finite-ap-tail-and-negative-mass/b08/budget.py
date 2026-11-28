from fractions import Fraction as F
import json
N=18; Vs=N**3; L=3*Vs; n=10_000_000
a_bits=10*n+6_000_000
h_bits=20_000*Vs
J_bits=400_000_000
sqrt_delta_extra_bits=500_000_000
assert a_bits==106_000_000
assert 2*n>2**24 and 20*n>a_bits+32
# a²/2^(~40) controls both discarded terms.
assert J_bits-h_bits>2*a_bits+50
assert sqrt_delta_extra_bits-h_bits>2*a_bits+50
assert sqrt_delta_extra_bits-(100*Vs+30)>2*a_bits+50
T_exponent_extra=17*2*sqrt_delta_extra_bits+4*a_bits+8+240*Vs
assert T_exponent_extra<20_000_000_000
# Compact C^1 cutoff plateau covers the full 0.99 logarithmic band.
# log(100/99)<1/99<1/80.
assert F(1,99)<F(1,80)
print(json.dumps(dict(Vs=Vs,links=L,harmonic_n=n,angular_observation_norm_bits=a_bits,global_H1_upper_bits=h_bits,angular_cutoff_J_log2=J_bits,D_definition='17496*((2^400000000+2)^2+16)',delta_negative_log2='2*D+1000000000',weighted_receiver_lower='2^(-40*D-20000000000)',thermal_mass_fraction_undetermined=True),indent=2))
