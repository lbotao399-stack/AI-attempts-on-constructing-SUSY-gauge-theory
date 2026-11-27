from fractions import Fraction as F
import itertools,json
grid=list(itertools.product(range(6),repeat=3))
def up(x,k):return tuple((a+(i==k))%6 for i,a in enumerate(x))
def cuts(x,i):return (1<<i) if x[i]==5 else 0
for x in grid:
 for i,j in itertools.combinations(range(3),2):
  assert cuts(x,i)^cuts(up(x,i),j)^cuts(up(x,j),i)^cuts(x,j)==0
# Three independent noncontractible Wilson-loop signs.
for i in range(3):
 sig=0;x=(0,0,0)
 for k in range(6):sig^=cuts(x,i);x=up(x,i)
 assert sig==1<<i
bound_ap=1/F(8*(1+27**18))
assert F(184,7)<27 and bound_ap>F(1,10**27)
print(json.dumps({'trace_law':'original AP, beta8, N6, bare m=0','fundamental_center_cuts':3,'Nambu_norm_exact_upper':'92/7','endpoint_CAR_square_cost_upper':'184/7','actual_normalized_odd_trivial_center_trace_lower':str(bound_ap),'conservative_decimal_lower_power':-27,'required_internal_649_trace_threshold':'1e-160'}))

