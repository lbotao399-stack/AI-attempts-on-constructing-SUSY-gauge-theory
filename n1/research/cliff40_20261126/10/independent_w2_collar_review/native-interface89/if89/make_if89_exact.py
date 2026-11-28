from pathlib import Path
s=Path('native48_orbit_shell_sixth_interface88_exact.py').read_text()
s=s.replace('if88-near{r}-{n}','if89-near{r}-{n}').replace('if88-det{r}-{n}','if89-det{r}-{n}').replace('(111,112,121,122,211,212,221,222)','(11100,21100,12100,11200,11110,11120,11101,11102)')
a=s.index('oldrank=json.load(');b=s.index('q87=',a)
s=s[:a]+r'''
oldrank=json.load(open('if86-rank.json'));r87=json.load(open('if87-rank.json'));r88=json.load(open('if88-rank.json'))
e4,ek4=map(Q,oldrank['rank_history'][1]);e5,ek5=map(Q,r87['residue_value_k']);e6,ek6=map(Q,r88['residue_value_k'])
eA,ekA=Q('6.248e-9'),Q('1.930e-7')
err_small=[(e4,ek4),(e5,ek5),(e6,ek6),(eA,ekA),(eA,ekA)]
err_first=[tuple(map(Q,J['rank_history'][0])) for J in (oldrank,r87,r88)]+[(Q('.001706501'),Q('.058623'))]*2
assert e4<Q('1.926e-8') and ek4<Q('4.221e-7') and e5<Q('1.2e-6') and ek5<Q('1.66e-5') and e6<Q('9.231e-7') and ek6<Q('1.110e-5')
def ad(X,Y):return X[0]+Y[0],X[1]+Y[1]
def md(X,Y):return X[0]*Y[0],X[0]*Y[1]+X[1]*Y[0]
def pd(X):
 u=(Q(1),Q(0))
 for x in X:u=md(u,x)
 return u
# First-order exact finite product of five radial factors through true shared t.
small=[(x,y+40*x) for x,y in err_small];first=[(x,y+40*x) for x,y in err_first]
vv,kk=pd((1+x,y) for x,y in small);v0,k0=vv-1,kk
for l in range(2,6):
 for J in combinations(range(5),l):
  v0,k0=ad((v0,k0),pd(ad(first[i],small[i]) if i in J else (1+first[i][0],first[i][1]) for i in range(5)))
# Extra finite-range centered primitive / C1 Taylor positive residuals plus arithmetic coefficient pads.
v0+=Q('1e-11');k0+=Q('1e-8')
assert v0<Q('3e-5') and k0<Q('.004')
'''+s[b:]
s=s.replace('full=Wn|{P,q86,q87,fresh};assert len(full)==88','new=(1,6,7,3);old=(1,6,5,3);zdet=(1,7,6,3);even=(1,6,6,3);xp=(1,7,8,3)\nfull=Wn|{P,q86,q87,fresh,new};assert len(full)==89')
s=s.replace('len(capW)==62','len(capW)==63').replace("assert len(aux)==3 and aux<=Y","assert len(aux)==3 and aux<=Y;aux.add(even)").replace('len(Y)==239 and Nr==187','len(Y)==243 and Nr==189').replace('center==1124 and E==1167','center==1140 and E==1193')
a=s.index('ng={};');s=s[:a]+r'''
assert v['go'][new]&(full-{new})=={old,zdet,xp}
assert set(nb(even))&full=={new,old,zdet} and even in v['fin'][new]&v['fin'][old]
assert all(co(even,q)==(1,0) for q in (new,old,zdet))
assert mm([co(even,q) for q in set(nb(even))-{new,old,zdet}])==[5,0,0]
assert not (v['fin'][new]&{tuple(q) for q in v['RE']['physical_new_C1']})
for oq,nx in ((old,(1,7,4,3)),(new,xp)):
 assert mm([co(oq,t) for t in set(nb(oq))-v['C1'].keys()])==[2,0,0]
 cs=[]
 for e in v['fin'][oq]-{even}:
  av=set(nb(e))&full;assert av in ({oq},{oq,nx})
  assert all(co(e,q)==(1,0) for q in av)
  f=mm([co(e,q) for q in set(nb(e))-av]);assert f in ([6,0,0],[7,0,0]);cs.append(f[0])
 assert sorted(cs)==[6,7,7,7,7]
'''+s[a:]
a=s.index('tt=(Q(0)');b=s.index('cap=tuple',a)
s=s[:a]+r'''
old=(1,3,4,5,6)
base={i:(ang(4,0) if i in (1,4) else U[i]) for i in old}
# With both x and x' independent clean, old q1/q4 always transmit their directions.
tt=ss=(Q(0),Q(0))
for n in range(2,6):
 for J in combinations(old,n):
  B=pro(base[j] for j in J)
  tt=AD(tt, (pairs[J] if n==2 else inner if J==(3,5,6) else B))
  ss=AD(ss,B)
m=(2*a**3+a);h=m*a**2;f=Q(1,6)
g=2*f*m*(2*a**4+2*a*b1+a*b1*p1)/3
gk=2*f*m*(208*a**4+104*a*b1+57*a*b1*p1)/3
g+=2*m*f*ss[0];gk+=2*m*f*ss[1]
# Native shared even t: normalized pair corrections PP, PT_x, PT_x' and
# triple H (at least one high mode, because 111 parity is exactly zero).
P1=ap(1,0,1);T1=ap(2,0,1)
ph=sub(P1,(a,31*a));th=sub(T1,(a*a,57*a*a))
# ap(1,0,1) first (2l+1)*a*p1=a; ap(2,0,1) first=a².
HH=AD(MD((Q(2),Q(0)),pro([P1,ph,T1])),pro([P1,P1,th]))
assert HH[0]<Q('1.735e-6') and HH[1]<Q('.000212')
# Product includes any subset of the five old angular interactions.
tt=AD(tt,pro([HH]+[AD((Q(1),Q(0)),U[j]) for j in old]))
bbound=pro([HH]+[AD((Q(1),Q(0)),U[j]) for j in old])
g+=2*m*f*bbound[0];gk+=2*m*f*bbound[1]
# Pure near PP: both x and x' available for clean transfer unless the
# corresponding old hinge is angular-active. Only-one old scalar factor vanishes.
tt=AD(tt,ap(6,0,2))
for n in range(1,6):
 for J in combinations(old,n):
  B=pro([ap(2+2*int(1 not in J)+2*int(4 not in J),0,2)]+[U[j] for j in J])
  if n>=2:tt=AD(tt,B)
  g+=2*m*f*B[0];gk+=2*m*f*B[1]
# Cross PT at one clean near endpoint and true detached c.
for near,other in ((1,4),(4,1)):
 r=a**3*p1**2
 g+=2*h*f*r/3;gk+=2*h*f*88*r/3
 for n in range(1,6):
  for J in combinations(old,n):
   if n==1:
    i=J[0]
    B=ap(5,0,2) if i==near else ap(9,0,2) if i==other else ap(6,1,3 if i==6 else 2)
   else:
    B=pro([ap(3+2*int(near not in J),0,2)]+[(base[j] if j==other else U[j]) for j in J])
   tt=AD(tt,B)
   g+=2*m*f*B[0];gk+=2*m*f*B[1]
t,tk=tt
assert t<Q('4e-5') and g<Q('.00065')
err=(t,E*t+tk,Smax*t+g,(E*Smax+Sextra)*t+Smax*tk+(E+500)*g+gk)
'''+s[b:]
s=s.replace('actual88','actual89').replace('88 restricted right law','89 restricted right law').replace('two other right odds','one other right odd').replace('if88-joined.json','if89-joined.json').replace("'cap88'","'cap89'")
a=s.index('files=[');b=s.index('\nd=dict',a)
s=s[:a]+'''files=['if89_joint_radial.py','make_if89.py','if86-rank.json','if87-rank.json','if88-rank.json','if86-shell125.csv','if86-shell131.csv','native48_orbit_shell_sixth_interface89_near.cpp','native48_orbit_shell_sixth_interface89_det.cpp','if88-joined.json']+[f'if89-{p}{r}-{n}.csv' for p in ('near','det') for r in (11100,21100,12100,11200,11110,11120,11101,11102) for n in (125,131)]+[f'if89-x{i}.txt' for i in range(3)]+[f'if89-z{i}{j}.txt' for i,j in [(0,0),(0,1),(1,0),(0,2),(2,0)]]'''+s[b:]
s=s.replace('six_hinge_cross_source_bound=','all_interface_cross_source_bound=').replace('additional_constant_k_center=1124,centered_score_envelope=1167','additional_constant_k_center=1140,centered_score_envelope=1193').replace("256^61 (no extra 10^225 for node-based closure)","256^61 * exp(-12), derivative already physical for the added rank factors").replace('actual_rank2_products_relative_residual=','five_factor_first_order_cross_product_residual=')
Path('native48_orbit_shell_sixth_interface89_exact.py').write_text(s)
