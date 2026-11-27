from fractions import Fraction as F
from pathlib import Path
from hashlib import sha256
import json
p=Path(__file__).parent
pins={'native-cell.json':'57f8d629fed621845d9ee8bf663f7c87b3310311edaa4d85962ccba90ef5af2c',
      'projective.json':'ac102d74a9730730b527b55fe2e678ba0e9ac37f75c62e940722299452e94035'}
for name,h in pins.items():assert sha256((p/name).read_bytes()).hexdigest()==h
N=36; V=N**4; sqrt_space=216;nc=3*V+1
delta=F(1,2**44); cap=F(1,12*V)
assert sqrt_space**2==N**3
assert F(1,648)-cap-16*delta>F(1,700)
Wbound=F(11,5)
assert Wbound**2>F(16,25)+4
# Parseval from AP inverse column at m=0, norm sqrt(N)/2=3.
p0_floor=F(2,N); port0=F(31,10); port=F(16,5)
assert F(3)/(1-cap/p0_floor)<port0
assert (1+700*16*delta)*port0<port
diff=4*sqrt_space*(2*48*delta*port*Wbound+Wbound**2*port0*port*16*delta+48**2*delta**2*700)
actiondelta=24*V*delta
assert 2*actiondelta<1
# min two walls at native beta=4; nonuniform norm probs <=2^35 exp(-373248+2D)
assert 2*4*N**3==373248
assert 35-(2*4*N**3-1)<-1006
err=diff+F(1,2**1000)
assert err<F(3,40_000_000)
# Conservative single-port plan fails at next dyadic radius using this same formula.
d2=2*delta
next_bound=4*sqrt_space*(2*48*d2*port*Wbound+Wbound**2*port0*port*16*d2+48**2*d2**2*700)
assert next_bound>F(3,40_000_000)
assert delta==2**28*F(json.loads((p/'native-cell.json').read_bytes())['delta'])
print(json.dumps(dict(scope='new actual native positive-cell radius only; no ambient measure or P claim',
 pins=pins,delta=str(delta),radius_expansion=2**28,source_port_bound=str(port0),perturbed_port_bound=str(port),
 whole_field_inverse_bound=700,full_projective_normalized_mark_upper=float(err),source_port_only_upper=str(diff),
 action_exponent_delta=float(actiondelta),even_character_defect_error_upper='2^-1000',
 gated_sensitive_target='3/40000000',next_double_radius_bound=float(next_bound),
 Haar_measure_strict_lower_exp=137*nc-37,Haar_measure_strict_upper_exp=131*nc-37,
 Haar_measure_ratio_to_prior_cell_strict_lower_exp=78*nc),indent=2))
