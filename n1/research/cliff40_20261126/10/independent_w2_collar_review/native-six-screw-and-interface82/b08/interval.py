"""Exact algebra on externally certified ORIGINAL directed integrals; not attestation."""
from fractions import Fraction as F
def recv(*, a4,a5,a6,z,n=18,beta=8,time_ap=True,row=2):
    if (n,beta,time_ap)!=(18,8,True) or row not in (2,3):
        raise ValueError("wrong native AP/source law")
    q=list(map(lambda v:tuple(map(F,v)),(a4,a5,a6,z)))
    if any(len(w)!=2 or w[0]>w[1] for w in q):
        raise ValueError("invalid directed intervals")
    A4,A5,A6,Z=q
    if Z[0]<=0 or A6[0]<=0:return {"strict_outside_majority":False,"reason":"unpaid positive common Z or U6"}
    if A5[1]<A6[0] or A4[1]<A5[0]:raise ValueError("impossible original positive spectral lag ordering")
    r=F(".99");k=(r**4+r**-4)/(r**3+r**-3)-1
    mu=max(F(0),A5[0]/A6[1]-1);nu=A4[1]/A6[0]-1
    if nu<2*mu+mu**2:raise ValueError("inconsistent native log-convexity")
    return {"strict_outside_majority":mu>k and nu<2*mu+mu**2+(mu-k)**2,"mu_lower":str(mu),"nu_upper":str(nu),"U6_lower":str(A6[0]/Z[1]),"common_Z_positive":True}
if __name__=="__main__":
    assert recv(a4=["2.215"]*2,a5=["1.487"]*2,a6=["1"]*2,z=["1"]*2)["strict_outside_majority"]
    assert not recv(a4=["1"]*2,a5=["1"]*2,a6=["1"]*2,z=["0","1"])["strict_outside_majority"]
    try:recv(a4=["1"]*2,a5=["0.8"]*2,a6=["1"]*2,z=["1"]*2)
    except ValueError:pass
    else:raise AssertionError("accepted impossible native lag order")
    print("interval algebra: exact synthetic fixtures only, no ambient input accepted")
