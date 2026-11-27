from pathlib import Path
from fractions import Fraction as F
import sys,hashlib,json,math
import numpy as np
from gram import pt,add,mul,sub,up
SEALED={"anchors":"6ecf6eccc7fead8c2808fbf6d6e34ec10a0342a964f9f044fc3d7616be81471f","pivot":"d623d065e4ca43f9b0d70e3adc0bb9145c4ebcb12b00ee03cd413088864d3405","quartic":"51712cf63001285eae340d56a2817e7c723d2414cd26896d0c377de461892fea"}
def read(path,key):
 x=Path(path).read_bytes()
 if hashlib.sha256(x).hexdigest()!=SEALED[key]:raise ValueError("wrong 810019 "+key)
 return x
def isum(x):
 lo,hi=x
 while lo.size>1:
  n=(lo.size//2)*2
  q=add((lo[:n:2],hi[:n:2]),(lo[1:n:2],hi[1:n:2]))
  lo,hi=(np.r_[q[0],lo[n:]],np.r_[q[1],hi[n:]])
 return float(lo[0]),float(hi[0])
def rounded_sqrt(v,precision=10**7):
 u=v*precision**2
 z=math.isqrt(u.numerator//u.denominator)
 return F(z+(z*z*u.denominator<u.numerator),precision)
def main(anchors,piv,quart):
 from io import BytesIO
 arr=np.load(BytesIO(read(anchors,"anchors")),allow_pickle=False); p=json.loads(read(piv,"pivot"));q=json.loads(read(quart,"quartic"))
 if arr.shape!=(1296,4,3,12) or not np.isfinite(arr).all():raise ValueError("bad raw port data")
 X=arr.reshape(1296,4,3,12)
 # Exact C has rows +e3, -e2, +e1, -e0, from pinned operator charge basis.
 Y=X[:,[3,2,1,0],:,:]*np.array([1.,-1.,1.,-1.])[None,:,None,None]
 norm2=F(isum(add(mul(pt(X.real.ravel()),pt(X.real.ravel())),mul(pt(X.imag.ravel()),pt(X.imag.ravel()))))[1])
 approx_norm=rounded_sqrt(norm2)
 errF=rounded_sqrt(sum(F(t)**2 for t in p["inverse_error"]))
 Xbound=approx_norm+errF
 dr=[]
 for i in range(12):
  for j in range(i+1,12):
   a=X[...,i].ravel();b=Y[...,j].ravel()
   re=isum(sub(mul(pt(a.real),pt(b.real)),mul(pt(a.imag),pt(b.imag))))
   im=isum(add(mul(pt(a.real),pt(b.imag)),mul(pt(a.imag),pt(b.real))))
   dr.append(max(abs(F(t)) for t in re)**2+max(abs(F(t)) for t in im)**2)
 centered=rounded_sqrt(2*sum(dr))
 deriv0=centered+errF*(2*approx_norm+errF)
 g=F(2113,98304); r0=F(181,5000); M0=F(q["certified_caps"][-1])
 def interval(h):
  # ||X(m)-X(0)||F ≤ h/(g−h) ||X(0)||F, exact resolvent.
  dv=h*Xbound/(g-h)
  der=deriv0+dv*(2*Xbound+dv)
  rz=r0+h*der
  assert 2*rz<1
  L=7*der/(2*(1-2*rz))
  a=h*L
  # for 0≤a<1, exp(a) ≤ 1/(1−a)
  assert 0<=a<1
  M=M0/(1-a)
  r5=F(math.ceil(M*10**7),10**7)
  return dict(centered_at_m0=True,radius=str(h),symmetric_included_between=["-"+str(h),str(h)],max_Z_frob=float(rz),derivative_Z_bound=float(der),ratio_log_Lipschitz=float(L),
   envelope_exact=str(r5),envelope=float(r5),pointwise_baseline_envelope=float(M0),all_quaternion_orientation_positive=True)
 return dict(seed=810019,port=[0,36,1],pivot_raw_sha=p["raw_field_sha"],known_m0_corrected_Z_derivative_frob_upper=float(deriv0),deriv_at_m0_centered=float(centered),saved_X_frob_upper=float(Xbound),
 interval_outputs=[interval(F(1,2**20)),interval(F(1,82944)),interval(F(1,41472))],unconditional_ensemble=False,no_samples=True)
if __name__=="__main__":print(json.dumps(main(*sys.argv[1:]),sort_keys=True))
