import itertools
import numpy as np
def run(c):
    m=1/216
    labels=np.array(list(itertools.product(range(c),repeat=4)))
    alias=np.array(list(itertools.product(range(3),repeat=4)))
    total=0.
    out={}
    for ap,mult in [(0,2),(0.5,1)]:
        shifted=labels.copy().astype(float)
        shifted[:,0]+=ap
        lp=0.
        for batch in np.array_split(shifted,(len(shifted)+127)//128):
            q=(2*np.pi/(3*c))*(batch[:,None,:]+c*alias[None,:,:])
            A=m+np.sum(1-np.cos(q),axis=-1)
            sin=np.sin(q)
            H=A*A+np.sum(sin*sin,axis=-1)
            w2=np.prod(((1+2*np.cos(q))/3)**2,axis=-1)
            assert np.max(np.abs(np.sum(w2,axis=-1)-1)) < 1e-12
            a=np.sum(w2*A/H,axis=-1)
            b=np.sum((w2/H)[:,:,None]*sin,axis=1)
            J=(1+a)**2+np.sum(b*b,axis=-1)
            lp+=np.log(H).sum()+np.log(J).sum()
            if ap==0 and batch[0,0]==0 and np.all(batch[0]==0):
                face=3*(1+a[0])/J[0]
                assert abs(face-3/217)<2e-14
                out["charged_p0_Schur"]=float(face)
        total+=mult*lp
        out[f"half_log_det_ap{ap}"]=float(lp)
    out["log_oriented_f"]=float(total-6*c**4*np.log(3))
    return out
if __name__=="__main__":
    print(run(9))
