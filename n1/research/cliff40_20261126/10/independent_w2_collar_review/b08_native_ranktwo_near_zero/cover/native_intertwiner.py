"""Matrix-free diagnostic of the physical repeated field and AP-cell embedding."""
from fractions import Fraction as F
import json,sys
from pathlib import Path
import numpy as np
sys.path.insert(0,str(Path(sys.argv[1])))
from proposal import background,mul
from test_transport_rank import native
geometry,shifts=native(Path(sys.argv[2]))
from ward_sample import hop
g2,g6=geometry(2),geometry(6)
q0,_=background(g2,1)
cell=np.ravel_multi_index((g6[0]%2).T,(2,2,2,2))
eta=np.where(g6[0][:,0]//2%2,-1,1).reshape(-1,1,1,1)
rng=np.random.default_rng(98)
v=rng.normal(size=(16,4,3,4))+1j*rng.normal(size=(16,4,3,4))
out=[]
for t in (F(0),F(1,13)):
    q=dict(q0)
    for site,d,axis,sgn in ((5,2,0,1),(8,2,1,-1)):
        u=[F(0)]*4
        u[0]=(1-(t/4)**2)/(1+(t/4)**2)
        u[1+axis]=sgn*(t/2)/(1+(t/4)**2)
        assert sum(x*x for x in u)==1
        q[site,d]=mul(u,q[site,d])
    U2=np.array([[q[x,d] for d in range(4)] for x in range(16)],dtype=float)
    U6=U2[cell]
    sw2,r2=shifts(U2,g2);sw6,r6=shifts(U6,g6)
    for d in range(8):
        np.testing.assert_array_equal(cell[sw6[d]],sw2[d,cell])
        np.testing.assert_array_equal(eta[:,0]*r6[d]*eta[sw6[d],0],r2[d,cell])
    h2=hop(v,sw2,r2)
    h6=hop(eta*v[cell]/9,sw6,r6)
    z=float(np.max(np.abs(h6-eta*h2[cell]/9)))
    assert z<5e-15
    out.append({"rational_path_parameter":str(t),"all_signed_adjoint_hops_coincide":True,"max_hop_intertwiner_error":z})
print(json.dumps(out,indent=2))
