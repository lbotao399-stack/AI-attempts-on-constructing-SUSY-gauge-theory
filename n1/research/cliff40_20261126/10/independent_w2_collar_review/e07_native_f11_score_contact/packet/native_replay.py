import contextlib
import io
import json
from pathlib import Path
import numpy as np
from scipy.linalg import lu_factor, lu_solve

pin = Path(__file__).with_name("native_pin.py")
s=pin.read_text().split('\nK=native(False)')[0]
exec(compile(s,str(pin),'exec'))
idx=np.array([c+6*index[x]+q*d for q in range(2) for x in (u,v) for c in range(6)])
J=np.array([[0,-1,0],[1,0,0],[0,0,0]],dtype=float)
base=R1.copy()
# native() is affine in the rotation. Recover the derivative of its exact bond coefficients.
def m24(R):
    global R1
    R1=R
    K=native(True)
    return K[np.ix_(idx,idx)]
K0=native(True)
G=lu_solve(lu_factor(K0),np.eye(2*d)[:,idx])[idx,:]
cut=m24(base)
H=m24(base+J@base)-cut
def mm(a,b):
    return np.einsum("ij,jk->ik",a,b,optimize=False)
assert np.isfinite(G).all() and np.isfinite(H).all()
tau=.5*np.trace(mm(G,H))
contact=mm(mm(G,H),G)[:12,:12]
# Fixed lexicographic largest native top-half entry chosen before looking at finite differences.
i,j=np.unravel_index(np.argmax(abs(contact)),contact.shape)
assert abs(tau.imag)<1e-10 and abs(contact[i,j])>1e-4
expected=tau*G[i,j]-contact[i,j]
def readout(theta):
    t=np.array([[np.cos(theta),-np.sin(theta),0],[np.sin(theta),np.cos(theta),0],[0,0,1]])
    A=np.eye(24)+mm(G,(m24(t@base)-cut))
    z=np.linalg.det(A)
    assert abs(z.imag)<1e-10 and z.real>0
    return np.sqrt(z.real)*np.linalg.solve(A,G)[i,j]
errs=[]
for h in (1e-3,1e-4,1e-5):
    fd=(readout(h)-readout(-h))/(2*h)
    errs.append(float(abs(fd-expected)))
assert errs[-1]<1e-9 and errs[-1] < abs(fd-tau*G[i,j])/1e4
print(json.dumps({"probe":"N6_fixed_field_F11_over_a_F00_at_base",
  "top_pair":[int(i),int(j)],"support":len(idx),"contact_abs":float(abs(contact[i,j])),
  "score_only_abs_error":float(abs(fd-tau*G[i,j])),"analytic_abs_error_by_h":errs,
  "native_thermal_receiver":False},sort_keys=True))
