from geometry import TF,TR
from fractions import Fraction as F
shared=[t for t,x,y,z in TF if (x,y,z)==(17,17,17)]
mate=[t for t,x,y,z in TR if (x,y,z)==(17,17,17)]
assert set(shared)=={8,18,28} and set(mate)=={5,15,31}
# Center pair commutes with arbitrary third q and multiplies product by (-1)^2.
centerA=[1,1];centerB=[-1,-1]
assert centerA[0]*centerA[1]==centerB[0]*centerB[1]
# Six actual initially flat plaquettes per hop, fundamental plaquette sign flips.
delta=6*sum(F(1)-z for z in centerB)-6*sum(F(1)-z for z in centerA)
assert delta==24 and 8*delta==192
print('same fundamental temporal holonomy different physical signed Wilson/Pf weight: exp(-192); unchanged adjoint Dirac and local marks')
