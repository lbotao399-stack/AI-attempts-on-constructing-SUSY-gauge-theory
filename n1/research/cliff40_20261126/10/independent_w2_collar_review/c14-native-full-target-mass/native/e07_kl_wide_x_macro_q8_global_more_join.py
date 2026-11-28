from pathlib import Path
s=Path('e07_kl_wide_x_macro_q8_reverse_global_join.py').read_text()
exec(s[:s.index('new_paths=')])
# Both signed assemblies apply recursive degree-five axis/cube correction.
import sys
name=sys.argv[1];assert name in ('minus8','plus2e8')
mass={'minus8':'-1e-8','plus2e8':'2e-8'}[name]
h=q(mass)
R={};X={};SX={};rows=0
for i in range(3):
 L=range(14 if i<2 else 6);raw=[]
 for a in L:
  f=J(f'e07_kl_wide_x_macro_q8_global_{name}_{i}_{a}.json')
  assert (f['xradial'],f['xangle'],f['mass'])==(i,a,mass)
  rr=f['rows']; rows+=len(rr)
  Z={(v['r'],v['n']):row(v)for v in rr}
  assert len(rr)==34 and set(Z)=={(r,j)for r in range(3)for j in range(14 if r<2 else 6)}
  AR={};SR={}
  for j in range(3):
   AR[j]=axis([Z[j,k]for k in range(6)])
   if j<2: SR[j]=angle([Z[j,k]for k in range(14)])
  SR[2],_,_=correct(ra,SR,AR)
  v=fsum([SR[j]for j in range(3)],RW);v[0]*=G
  raw.append(v)
 X[i]=axis(raw[:6])
 if i<2:SX[i]=angle(raw)
SX[2],_,_=correct(xa,SX,X)
N,D,C=fsum([SX[i]for i in range(3)],XW)
assert rows==1156
J0=J('e07_kl_wide_x_macro_q8_reverse_global_join.json')
N0=rd(J0['N'])
slope=(N-N0)/h
for i,j in SX.items():print('native real signed-mass xradial',i,j[0])
print('N at genuine real signed mass',N,'raw same-free scale one-sided secant',slope,'pointwise atoms',rows*72)
Path(f'e07_kl_wide_x_macro_q8_global_{name}_join.json').write_text(json.dumps(dict(scope='same complete m0 x/r domain, physical AP at real signed node, exact Arb join, true same-free normalized raw',mass=mass,N=N._mpi_,D_pstar=D._mpi_,cap_D_pstar=C._mpi_,raw_secant=slope._mpi_,atoms=rows*72,sha=pins),indent=2)+'\n')
