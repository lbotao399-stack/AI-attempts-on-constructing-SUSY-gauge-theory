from fractions import Fraction as F
n=0
for J in [1,2,4,6,9]:
 K=2*J+8
 last=None
 for L in [3,5,9,17,33,65,129,257,513]:
  p=2*(J+3)*L-1;Cn=16*p;dq=F(1,4)
  assert Cn>=4*p and Cn<=32*(J+3)*L
  loose=260*K*K+K*Cn
  sharp=260*K*K+F(K*Cn,L)
  assert 256*K*K<=sharp and p*(Cn+4*K*L)<=sharp*L*L
  k=4*(2/dq)*(2*loose+4*K)/L**2
  ks=4*(2/dq)*(2*sharp+4*K)/L**2
  assert ks<=k
  assert k*L<=4*(2/dq)*(2*(260*K*K+K*32*(J+3))+4*K)
  assert ks*L*L<=4*(2/dq)*(2*(260*K*K+K*32*(J+3))+4*K)
  Cf=F(3,L*L)+2*k
  if last is not None:assert Cf<last
  last=Cf;n+=1
print('PASS:',n,'exact Cn(L), loose and sharp physical coefficient rates')
