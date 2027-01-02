from fractions import Fraction as Q
import random
r=random.Random(900)
for _ in range(1000):
  n=6;m=7
  local={j for j in range(m) if r.randrange(2)}
  selected=[bool(r.randrange(2)) for j in range(m)]
  frozen=[Q(r.randrange(3)) for j in range(n)]
  L=[[Q(r.randrange(-5,6)) for j in range(n)] for i in range(m)]
  # Actual complete no-frozen potential: local selected columns with nonzero frozen are absent.
  for i in local:
    if selected[i]:
      L[i]=[x if not frozen[j] else Q(0) for j,x in enumerate(L[i])]
  raw=[Q(r.randrange(-5,6)) for i in range(m)]
  correction=[Q(r.randrange(-4,5)) for i in range(m)]
  origL=[row if sel else [Q(0)]*n for row,sel in zip(L,selected)]
  origf=[f+sum(x*z for x,z in zip(row,frozen)) if sel else Q(0) for f,row,sel in zip(raw,L,selected)]
  fAN=[f+correction[i] if i in local and selected[i] else f for i,f in enumerate(origf)]
  radialL=[L[i] if selected[i] else [Q(0)]*n for i in range(m)]
  radialf=[(raw[i]+correction[i] if selected[i] else Q(0)) if i in local else origf[i] for i in range(m)]
  assert radialL==origL and radialf==fAN
  a=[Q(r.randrange(-4,5)) for j in range(n)]
  assert [sum(x*z for x,z in zip(row,a))+f for row,f in zip(radialL,radialf)]==[sum(x*z for x,z in zip(row,a))+f for row,f in zip(origL,fAN)]

# scalar analogue of complete coarse mismatch/complement/defect.
# M^2+N^2=1, choose physical e-prime on complement null sector N=0.
for _ in range(500):
    M=Q(1);N=Q(0);t=Q(r.randrange(-5,6),3)
    ep=t;e=t
    assert ep*(M*e-ep)==0 and (N*ep)**2/2==0 and ep*(1-M*M-N*N)*ep/2==0
    dM=Q(r.randrange(-3,4),100000);de=Q(r.randrange(-3,4),100000);dN=Q(r.randrange(-3,4),100000)
    Mc=M+dM;ec=e+de;Nc=N+dN
    assert Mc*ec-M*e==(Mc-M)*ec+M*(ec-e)
    assert Mc*Mc-M*M==(Mc-M)*Mc+M*(Mc-M)
    assert Nc*Nc-N*N==(Nc-N)*Nc+N*(Nc-N)
print("PASS 1000 exact local radial endpoint/fAN identities +500 short cut product splits")

