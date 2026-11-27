from decimal import Decimal as D,getcontext
from pathlib import Path
import sys,json,hashlib
getcontext().prec=55
x={i:D(i).ln() for i in (6,12,36,48)}
p=D("3.1415926535897932384626433832795028841971693993751")
rows=[]
for k in (x[36],x[36]/2,x[6]/2,4*p*p/3):
 rows.append(dict(K0=str(k),betaW={str(i):str(4*x[i]/k) for i in x},in_scope_N36_beta_at_least4=4*x[36]/k>=4))
assert abs(D(rows[1]["betaW"]["6"])-4)<D("1e-50")
assert abs(D(rows[2]["betaW"]["36"])-16)<D("1e-50")
print(json.dumps(dict(period_not_rg_depth=True,rows=rows,formal_one_loop_only=True,
 formal_coupling={"s_g_inverse_squared":str(3/(4*p*p)),"s_beta_W":str(3/p**2),"L3_step_beta_W":str(3/p**2*D(3).ln())},
 candidate_mass_endpoints=["-1/20155392","0"],physical_chart_admitted=False),
sort_keys=True))
