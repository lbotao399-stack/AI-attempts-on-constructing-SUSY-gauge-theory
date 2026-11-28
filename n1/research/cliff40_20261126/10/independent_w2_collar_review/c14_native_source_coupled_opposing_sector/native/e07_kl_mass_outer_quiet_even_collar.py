from pathlib import Path
s=Path('e07_kl_mass_outer_collar.py').read_text()
# Reuse literal native geometry, gauge-invariant disjoint remote markers, and true q relation.
exec(s[:s.index("# Keep all genuinely dependent")])
outside=4*6**4-len(active)
all_edges=[(z,a)for z in sites for a in range(4)]
ban=active|{b,c}
quiet=set(all_edges)-(source|wal|ban)
parent={a:a for a in sites}
def find(x):
 while parent[x]!=x: parent[x]=parent[parent[x]];x=parent[x]
 return x
tree=[]
for x,a in sorted((z for z in all_edges if z not in ban),key=lambda z:(z in quiet,z)):
 u,v=find(x),find(sh(x,a,1))
 if u!=v: parent[u]=v;tree.append((x,a))
assert len(tree)==1295 and len(set(tree))==1295
Q=quiet-set(tree); n=len(Q); residual=outside-len(tree)
assert n>700 and residual==3883
assert all(q!=x and not (x in source|wal)for x in Q)
gfile='e07_kl_mass_quiet_directed_slope_gate.json'; G=rd(gfile)
assert F(G['target_mass_radius'])==F(1,41472)
rlo,rhi=map(F,G['individual_same_law_ratio_range']);assert rhi<0
h=F('.0064407164864')
C=F(2200); S=F('.001'); I=F(22);J=F(23)
# First open all busy residuals by a true physical pointwise comparison.
rb=F('1e-20');rq=F('2e-11')
db=20*rb
assert I/(1-I*(db+16*rq))<J
# Original Wilson and Pf shifts, including inactive factors for between-sheet weights.
Lb=7776*J*db/(1-J*db)+16*8*7776*rb
Y0=2*C*I*S
DD=2*(15000*rb*J*(S+100*rb)+C*I*J*db*(S+100*rb)+C*I*100*rb)
budget_busy=h*(DD+Y0*Lb)
lo,hi=rlo-budget_busy,rhi+budget_busy;assert hi<0
# Then restore quiet product Haar, one exact symmetric original quaternion cap at a time.
# D derivatives along t -> exp(t theta n) U0 are rank≤8 into both AP spin endpoints.
# Mean odd variation cancels by exact direction n -> -n, no independence of Wick/Pf.
theta=rq/(1-rq*rq/4)
B1=4*J*2+48
B2=4*(4*J+4*J*J)+48
assert B1*theta<1
EXP=1/(1-B1*theta)
# Signed source does not read ANY quiet link: C and S globally fixed in each quiet move.
S1=S+100*rb; C1=C+15000*rb
K0=2*C1*J*S1
K1=2*C1*S1*(J*J*2)
K2=2*C1*S1*(2*J**3*4+J*J*4)
dD=EXP*(B2+B1*B1)*theta*theta/2
dN=EXP*(K2+2*B1*K1+(B2+B1*B1)*K0)*theta*theta*h/2
assert n*dD<1
DDs=n*dD
NNs=n*dN/(1-DDs)
# With every sign-conditioned normalizer held original and positive, telescope raw N,D.
Nbox=(lo-NNs,hi+NNs);assert Nbox[1]<0
Dbox=(1-DDs,1/(1-DDs))
Lr=(Nbox[0]/Dbox[0],Nbox[1]/Dbox[1])
# Gauge-invariant actual trace markers from six remote temporal-spatial 01 words.
sig_words=[word((i,3,3,3),plane(0,1))for i in range(6)]
# Quiet and busy can move these marks; their original max link chord is rq.
assert not ({e for w in sig_words for e in w}&(active|{((5,0,0,0),1)}))
sig=[tuple(t in ((i-1)%6,i) for t in range(6))for i in range(6)]
assert len(set(sig))==6
st=F(1,200);rw=(1-st*st)/(1+st*st);rv=2*st/(1+st*st)
assert 8*rq < (1-rw*rw+rv*rv)/3
exp_h=(3*20+2)*(residual-n)+34*n # 24<100
old=rd('e07_kl_mass_outer_collar.json')['one_residual_geometric_Haar_lower_decimal_exponent']
print('quiet residual',n,'tree',len(tree),'busy',residual-n,'geometric lower exponent',exp_h, 'gain',old-exp_h)
print('ordinary pointwise cost',float(budget_busy),'quiet symmetric raw N,D (relative)',float(NNs),float(DDs))
print('original positive Haar open union target mass ratio',*[float(x)for x in Lr])
Path('e07_kl_mass_outer_quiet_even_collar.json').write_text(json.dumps(dict(scope='six disjoint true outer collar union, same native D4/H and original positive uncut denominator; quiet moves integrated symmetrically, not pointwise, target mass interval',
quiet_residual_count=n,busy_residual_count=residual-n,tree=len(tree),quiet_radius=str(rq),busy_radius=str(rb),native_same_D_target_ratio=list(map(str,Lr)),ordinary_transport_ratio_drift=str(budget_busy),integrated_quiet_normalizer_and_N_drift=list(map(str,(DDs,NNs))),geometric_collar_lower_power10=exp_h,geometric_lower_gain_decimal_orders=old-exp_h,actual_quiet_residuals=sorted(Q),parents={f:sha256(Path(f).read_bytes()).hexdigest()for f in [pdat,gfile,'e07_kl_mass_outer_collar.json']}),indent=2))

