"""Canonical raw axial/canonical charged protected Fierz pair, exact field-order conventions."""
import numpy as np
import anomaly_readers as A,charge_neutral_readers as C
GAMMA=A.B.G;G5=np.diag([1,1,-1,-1]);CI=A.CI;CM=-CI
BAX=np.array([(CM@g@G5)[:2,2:].ravel() for g in GAMMA])
TV=(GAMMA@CI)[:,:2,2:]
def cf(M,mx,my):
 # Full spin/color centered P in native spin-major dimensions (12,12).
 p=M.reshape(4,3,4,3).transpose(1,3,0,2)
 q=p[:,:,:2,2:];r=p[:,:,2:,:2];diff=q-r.transpose(0,1,3,2)
 # P=-R Ci, since Ci^-1=−Ci, R=P Ci.
 R=p@CI
 w=-np.einsum('mij,abji->abm',G5@GAMMA,R)/4
 v=np.einsum('mij,abji->abm',GAMMA,R)/4
 reconstruct=np.einsum('abm,mij->abij',v,GAMMA)+np.einsum('abm,mij->abij',w,G5@GAMMA)
 direct=2*np.linalg.det(diff).sum();quad=8*np.sum(w*w)
 cc=C.neutral_cross(M);disc=mx[:,None]*my[None,:]
 aa0=np.einsum('mi,ij,mj->',BAX,cc,BAX);aax=BAX@mx;aay=BAX@my;local=np.sum(aax*aay);aaf=aa0+local
 b21=C.charge(M,2,3,0,1);b12=C.charge(M,0,1,2,3);ms=-(b21+b12)/2
 fc=aa0+4*ms;ff=aaf+4*ms
 errors=dict(qr_clifford=float(np.max(abs(diff+2*np.einsum('abm,mij->abij',w,TV)))),Clifford_reconstruction=float(np.max(abs(R-reconstruct))),w_imag=float(np.max(abs(w.imag))),v_imag=float(np.max(abs(v.imag))),det_vs_quad=float(abs(direct-quad)),Fcross_vs_det=float(abs(fc-direct)),Ffull_vs_det_singleton=float(abs(ff-direct-local)))
 return dict(canonical_AA_full=A.fmt(aaf),canonical_AA_cross=A.fmt(aa0),axial_singleton_x=A.fmt(aax),axial_singleton_y=A.fmt(aay),axial_local_product=A.fmt(local),M_sym=A.fmt(ms),Fcross=A.fmt(fc),Ffull=A.fmt(ff),quadratic_pseudovector=A.fmt(quad),det_discrepancy=A.fmt(direct),w=A.fmt(w),v=A.fmt(v),centered_cross_block=A.fmt(M),errors=errors,protected_ratio=A.fmt(-aaf/(4*ms)) if abs(ms)>1e-14 else None)
