from fractions import Fraction as F
from pathlib import Path
import json,sys
v=json.loads(Path(sys.argv[1]).read_text())
assert v['status']=='ENCLOSURE_INPUT_NUMERIC_PASS' and v['nodes']==88660
g=400*F(1,2**53)/(1-400*F(1,2**53)); assert g<F(5,10**14)
f=lambda k:F(1,10**k)
P0=f(11);E=2*f(8);M=5*f(8);RLU=f(8);RX=3*f(9)
assert 68*(f(12)+g*1920+f(14))<RLU
assert 35*(f(12)+g*960+f(14))<RX
assert (2+P0)*E+(2+E)*P0+68*(g*390+f(14))<M
rho=17*(M+RLU)
assert (1+rho)**24*(1+f(12))<1+f(4)
assert (1-rho)**24*(1-f(12))>1-f(4)
ez=17*(P0+2*M+RX)
eg=(2*2)*ez+2*(2+P0)*E+5*P0+f(8)
assert eg<8*f(6)
O=f(4)
assert 4*eg+f(8)<O
tau=2*f(4)
assert (1+f(6))**3*(1+f(8))*(1+f(4))*(1+f(12))<1+tau
assert (1-f(6))**3*(1-f(8))*(1-f(4))*(1-f(12))>1-tau
zlo,zhi=F(109,10**7),F(110,10**7)
mlo,mhi=F(72,10**10),F(73,10**10)
assert zlo<F(v['Z_hat'])<zhi and mlo<F(v['M_hat'])<mhi and F(v['M_absolute_sum'])<f(6)
ezn=tau*zhi+f(14)+4*f(18)
emn=tau*f(6)+(1+tau)*O*zhi+f(14)+3*f(15)
assert (mlo-emn)/(zhi+ezn)>4*f(4)
assert (mhi+emn)/(zlo-ezn)<9*f(4)
rawradius=F(1,2**48)
assert 7776*64/(1-64*rawradius)+8*4*7776<10**6
assert (4*10**6*816+2*10**5)*rawradius<2*f(5)
print(json.dumps(dict(status='CERTIFIED_CONDITIONAL',fixed_exterior_BB_interval_open=['0.0004','0.0009'],positive_on_open_exterior_chord_ball_radius=str(rawradius),uniform_exterior_BB_lower='0.00038',not_global_G1=True,per_node_Pf_relative=1e-4,per_node_BB_absolute=1e-4,both_arithmetic_and_truncation_included=True),indent=2))
