from decimal import Decimal as D
import numpy as np
def d(x):return D(str(float(x)))
m=np.load('e07_mixed_global_abs.npz');c=np.load('e07_C_streamed_gram.npz')
assert int(m['n'])==int(c['n'])==84240 and int(m['row'])==int(c['row'])==8
assert abs(d(m['coverage'])-d(c['coverage'][0]))<D('1e-15')
x,uc,ud=map(D,['.0241','1.50','1.92'])
k=uc*ud*x*x; aa=uc/(1-k); bb=ud/(1-k); rr=uc*ud*x/(1-k)
P=D(16).sqrt()*aa; Q=D(8).sqrt()*bb; R=D(16).sqrt()*rr
# exact compact original joined Pf law is positive; pointwise caps propagate under same uncut normalization.
port=[P*Q+D(120).sqrt()*rr**2,P*R,Q*R]
bound=[u*(d(v)+d(w))*D('1.000001') for u,v,w in zip(port,m['abs'],m['err'])]
cc=D(120).sqrt()*aa**2*(d(np.linalg.norm(c['K']))+3*d(c['budget'][1])+D('6e-10')*d(c['budget'][0])+D('1e-27'))
dw=D('1.345e-17')
s=sum(bound)+cc+dw
print('true compact joint mixed clique Frobenius caps',port,'k (even Schur)',k)
print('raw absolute global mixed caps 2+2,3+1,1+3',bound)
print('raw absolute complete degree-two correction',s,'known C and WJ pure',cc,dw,'remaining after gate',D('3.43e-14')-s)
# Only if the authenticated first-shared-M and positive uncut AP denominator gates from the prior note are reused.
n0=D('-8.447881348653494e-14')
raw_round=D('1.73e-14'); shared_M=D('1.60135e-14')
# Higher source Pf×resolvent .068 and scalar .044 after the true paired degree-two correction.
tail=D('.068')*(D('1.73804e-14')+D('4.58510e-13')/2)+D('.044')*D('2.16219e-16')/2
direct_g_arith=D('8.21e-17')
R=s+raw_round+shared_M+tail+direct_g_arith
lo,hi=n0-R,n0+R
Dc=D('0.0023259116334591688'); Dr=D('0.0000035095941741')
assert Dc>Dr
joined=sorted([x/y for x in (lo,hi) for y in (Dc-Dr,Dc+Dr)])
print('fresh first+second+tail t2 raw interval',lo,hi,'rho only if archived first port pads accepted')
print('strict same AP frozen nine-link candidate',joined[0],joined[-1],'remaining N gap',-hi,'truncation',tail,'no integration over exterior')
