from decimal import Decimal as D
from fractions import Fraction as F
import numpy as np,json
p=np.load('e07_odd_delta_full_2.npz')
assert int(p['n'])==84240 and int(p['row'])==8
def d(x):return D(str(float(x)))
m=p['K1'];m=(m-m.T)/2
u,s,v=np.linalg.svd(m,full_matrices=False)
mm=lambda A,B:np.einsum('ij,jk->ik',A,B,optimize=False)
e=np.linalg.norm(mm(u*s,v)-m);a=np.linalg.norm(mm(u.conj().T,u)-np.eye(72));b=np.linalg.norm(mm(v,v.conj().T)-np.eye(72))
assert max(a,b)<1e-9 and e<1e-20
nuc=d(s.sum())*(1+d(a)+D('1e-10'))*(1+d(b)+D('1e-10'))+D(72).sqrt()*d(e)+D('1e-25')
kerr=d(p['ferr'])+D('2e-10')*d(p['fref'])
Mcap=D('2'); Merr=D('.036972'); Mr=Merr*(nuc+kerr)+Mcap*kerr
arch=np.load('e07_nine_shared_2.npz')['M']
assert max(np.linalg.norm(arch,ord=1),np.linalg.norm(arch,ord=np.inf))<2
x,uc,ud=map(D,['.0243','1.50','1.92']);k=uc*ud*x*x
P=D(16).sqrt()*uc/(1-k);Q=D(8).sqrt()*ud/(1-k);rr=uc*ud*x/(1-k); R=D(16).sqrt()*rr
caps=[P*Q+D(120).sqrt()*rr**2,P*R,Q*R,3*D(120).sqrt()*(uc/(1-k))**2,3*D(28).sqrt()*(ud/(1-k))**2]
r2=sum(a*(d(b)+d(c))for a,b,c in zip(caps,p['abs'],p['err']))*D('1.000001')
rt=sum(map(d,p['higher']))*D('1.000001')
tv=F(json.load(open('e07_odd_q21_rules.json'))['rules']['derivative9']['tv_upper'])
rr=d(float(tv))*D('1.01e-9')+D('1e-22')
center=d(p['base'])+d(p['correction'].real)
rad=Mr+r2+rr+rt
i=(center-rad,center+rad)
out=max(map(abs,i))
assert out<D('1e-10')
print('t2 actual full nine original Wilson-only normalized-B derivative base + first correction',d(p['base']),d(p['correction'].real),'coverage',d(p['coverage']))
print('actual t2 full nine Wilson-only source derivative first/quad/high/raw radius',Mr,r2,rt,rr)
print('t2 full-nine B-normalized signed tangent outward interval',*i,'uniform absolute cap for named one true derivative',out)
print('multiplying by same positive archived Z_B translates to absolute bare source derivative, not derivative of Z_B or total quotient')
