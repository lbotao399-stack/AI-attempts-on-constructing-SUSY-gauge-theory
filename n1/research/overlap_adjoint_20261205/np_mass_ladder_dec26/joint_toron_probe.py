"""Compare existing fixed-V collective toron proposals to joint midpoint V transport."""
import numpy as np,math,json,time
import bridge as B
import ladder as L
def joint_transport(P,PP,V):
    # principal SU2 square root of PP P†; for R=Sqrt(Q), R_rev=R†.
    Q=PP@P.conj().transpose(0,2,1)
    a=Q.trace(axis1=1,axis2=2).real/2
    if np.any(a<-.99999999):return None
    R=(Q+B.I2)/np.sqrt(2*(1+a))[:,None,None]
    return R@V
def logs(P,V):return np.array([B.logplaquette(p,v,6.) for p,v in zip(P,V)])
def main():
    seed=812944;rng=np.random.default_rng(seed);G=B.Geometry((4,)*4)
    for path in ('ladder_36102.npz','ladder_91304.npz'):
      with np.load(path,allow_pickle=False) as z:U=z['U'][-1];V=z['Vaux'][-1]
      P=G.all_faces(U);base=logs(P,V).sum()
      for angle in (.1,.25,.5):
        fixed=joint=fs=js=both=0;inv=0.;records=[]
        for k in range(64):
          mu=int(rng.integers(4));axes=B.layer_axes(G,U,mu)
          assert axes is not None
          theta=float(rng.uniform(-angle,angle));UU=B.distributed_update(G,U,mu,axes,theta);PP=G.all_faces(UU)
          W=joint_transport(P,PP,V);assert W is not None
          Wback=joint_transport(PP,P,W);inv=max(inv,np.max(abs(Wback-V)))
          a=float(logs(PP,V).sum()-base);b=float(logs(PP,W).sum()-base);l=float(np.log(rng.uniform()))
          fa=l<a;ja=l<b;fixed+=fa;joint+=ja;fs+=np.isfinite(a);js+=np.isfinite(b);both+=fa and ja
          records.append([mu,theta,l,a if np.isfinite(a) else None,b if np.isfinite(b) else None])
        print(json.dumps(dict(seed=seed,archive=path,angle=angle,n=64,fixed_accepted=int(fixed),joint_accepted=int(joint),fixed_support=int(fs),joint_support=int(js),both=int(both),inverse_defect=inv,proposals=records)),flush=True)
if __name__=='__main__':main()
