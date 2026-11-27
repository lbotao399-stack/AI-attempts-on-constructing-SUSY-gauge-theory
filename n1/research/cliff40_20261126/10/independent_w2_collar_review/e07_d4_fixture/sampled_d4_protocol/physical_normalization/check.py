import json,sys
from fractions import Fraction as F
from pathlib import Path
import numpy as np
P=Path(__file__).resolve().parent
sys.path.insert(0,str(P.parent.parent))
from wilson_gauge import PLANES,geometry,curvature
def clover():
    g=geometry(4); V=len(g[0]); ans=[]
    pair=PLANES.index((0,1))
    for e in (1/32,1/64,1/128):
        u=np.zeros((V,4,4));u[:,:,0]=1
        for mu,col in ((0,1),(1,2)):
            u[:,mu]=0; u[:,mu,0]=np.cos(e/2);u[:,mu,col]=np.sin(e/2)
        f,_=curvature(u,g);v=f[:,pair,:]
        np.testing.assert_array_equal(np.broadcast_to(v[0],v.shape),v)
        s=v[0]/e**2
        assert abs(s[2]-1)<e**2 and np.max(abs(s[:2]))<e
        ans.append([e,s.tolist()])
    return ans
def exact_engineering():
    payload=json.loads((P.parent/'near_zero_one_source'/'receipt.json').read_text())
    m=next(o for o in payload['marks'] if o['m']=='-1/5184')
    # Exact rational reproduction up to one binary64 subtraction rounding,
    # not physical lattice-spacing inference.
    suffix=[]
    for k in range(3):
        for j in range(2):
            a,b=map(F,(m['raw_links'][0][k][j],m['raw_links'][1][k][j]))
            z=(a-b)/2
            test=m['raw_D4'][k][j]; assert test==float(z)
            suffix.append(float(z))
    return suffix
print(json.dumps(dict(pinned_clover_scaled_normalization=clover(),center_raw_D4_exact_binary_rounding=exact_engineering(),
    scope='constant smooth-link fixture and exact finite linear recombination; no chains or continuum claim'),indent=2))

