"""Source-pinned SU(2) fundamental one-bond factor; never an admission certificate."""
import hashlib, json, sys
from fractions import Fraction as F
from pathlib import Path
import mpmath as m

SOURCE_SHA = {'Block.lean':'b5b53828c5fb3fe94e1a69a4b0a24625371290ad',
              'MatrixGroup.lean':'9db6c958d7502f354bb0562cec862ac6b7fd2364'}

def pin_sources():
    for name, sha in SOURCE_SHA.items():
        data=(Path(__file__).parent/'sources'/name).read_bytes()
        got=hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()
        if got!=sha: raise ValueError('source pin mismatch: '+name)

def rational(x):
    if type(x) not in (int,str): raise ValueError('exact integer/rational required')
    return F(x)

def link(x):
    if not isinstance(x,list) or len(x)!=4: raise ValueError('unit quaternion must have four real rational coordinates')
    u=tuple(map(rational,x))
    if sum(y*y for y in u)!=1: raise ValueError('not a unit quaternion')
    return u

def jet(beta, penalty, v, q, digits=45):
    beta,p=map(rational,(beta,penalty))
    if beta<0 or p<=0: raise ValueError('require beta >= 0, penalty > 0')
    v,q=link(v),link(q)
    r=sum(a*b for a,b in zip(v,q)) # scalar part of V Q^{-1}
    if beta==0: return F(1),p*r,p*p*(r*r-F(1,4))
    with m.workdps(digits):
        a=lambda v:m.mpf(v.numerator)/v.denominator
        z=a(beta*p)
        h=2*m.besseli(1,z)/z
        mu=m.besseli(2,z)/m.besseli(1,z)
        var=1-mu**2-3*mu/z
        k=m.exp(z*a(r))/h
        s=a(p)*(a(r)-mu)
        return +k, +(k*s), +(k*(s*s-a(p*p)*var))

def export(d):
    pin_sources()
    if d['representation']!='SU2_fundamental': raise ValueError('unsupported representation')
    k,kb,kbb=jet(d['beta_rep'],d['kernel_penalty'],d['terminal_link'],d['predicted_link'])
    return {'status':'LINK_FACTOR_ONLY_NOT_ADMITTED', 'K':str(k),'K_beta':str(kb),'K_beta_beta':str(kbb)}

if __name__=='__main__':
    print(json.dumps(export(json.load(sys.stdin)),indent=2))
