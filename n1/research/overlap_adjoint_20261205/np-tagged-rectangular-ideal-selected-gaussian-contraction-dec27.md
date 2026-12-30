# Support-aware ideal rectangular graph: selected rooted Gaussian contraction
27 December UTC. /root/944_ward_scope, OpenAI Codex. Research only, no repository write/score. Extends `np-tagged-rectangular-ideal-graph-grade2-executable-dec27.md` controlled ideal graph; exact runnable inline Python below. Independent of #1003 repair. Coordinate with npcoef full unmasked phase transfer and 945 Fourier q covariance; this is a distinct selected-mode, record-tagged diagnostic.

## Gaussian model and exact contraction
Gauge field periodic fine 2^4, real one-color Cartan linear coordinates on 64 oriented links. Root-fixed BFS tree15 (chosen excluding prior two trial links), live49. Form B=d1 by literal oriented plaquette boundary, Q average of each of four direction links (coarse harmonic constraint with coefficient1). Actual finite ideal density proportional exp(−A^T H A/2), H=B^TB+Q^TQ restricted to tree slice. It is positive: computed minimum eigenvalue .01693620818. No microscopic nonperturbative measure or donor actual fitted gauge construction is claimed. Its full covariance C=H^-1. Select the two local live links e1=((0,0,1,1),axis1), e2=((0,1,1,1),axis0), and use their actual covariance **marginal**
    C_sel=[[4.7708333333,−4.2916666667], [−4.2916666667,8.9166666667]].
In graph evaluation keep only these two field components; other Gaussian coordinates are discarded. This is exactly the selected-marginal Gaussian law, not integrating a graph's dependence on all 49 variables. The root graph is the same controlled ideal rectangular spin model as preceding note, not native donor stationary projector. Active/link and differentiated full path vertex support tags are retained, constant free matrices fixed background, ideal short selector ≤3 vertices.

For coefficient Y2(a,b)=a²T11+b²T22+ab T12, extract T11,T22,T12 by exact linear polarization of tagged dictionaries before read (T12=Y2(1,1)−Y2(1,0)−Y2(0,1)); every support tag union and ordered matrix product uses the preceding validated rectangular jet engine. On a path with both selected potential links the full path tag is retained in all three cases; ideal selector acts only on vertex support, not which variation happened to be zero. Exact Gaussian second moment contraction is
    E[Y2]=C11 T11+C22 T22+C12 T12 .
No factor of two on T12 because it is the coefficient of ab, not the second directional coefficient with a half convention. Reflection/gauge phase Ward identities were checked for individual full graphs in preceding note. This selected asymmetric gauge covariance is not assumed to produce a Spin(4)-invariant final axial field.

## Executed signed outputs
Contracted support records 29, Frobenius norm .00026829793055396. Γ=diag(−,−,+,+), Pc=P+, read −Tr(γ_{−,+}†Y_{−,+})/2. Full axial projection (~0,~0,+1.34148965e−4,−1.34148965e−4). Short≤3 vertices all ≲6e−17; long equals full. Size5 contributes axis2 −7.931686893e−6 and size6 +1.4208065217e−4; their sum is +1.34148965277e−4. Opposite signs on axis3. Support sizes 2,3,4,5,6,7 have respectively 2,1,2,7,8,9 records. This is a genuine covariance-contracted controlled ideal full-minus-short signed graph read, not reconstructed from Fourier data.

Independent direct check: eigensolve the unexpanded Wilson H and literal root path transports S at each Gaussian quadrature sample. Compute exact rectangular Y=−MGN. Five-point Gauss-Hermite per coordinate, with C_sel Cholesky and even Gaussian weights, estimates E[Y(εA)]. Subtract Y(0) and divide by ε². For ε=.04,.02,.01, full matrix errors vs exact contracted coefficient are 3.41147e−6,8.55775e−7,2.14126e−7 (ratio ≈4, expected O(ε²) since odd moments cancel). Axis2 values .0001324432301,.0001337210776,.0001340419022 converge to .0001341489653. Axis3 mirrors. This validates the actual Gaussian contraction of the graph, not only its aggregated read. Quadrature is a finite numerical convergence check and not a rigorous error bound for unexpanded Gaussian tails.

Scope remains: full all-mode Gaussian of the graph is not computed; other graph and W4 terms of marked source are absent; the ideal short selector is active/path vertex count, not native donor connected cover with actual masks/guards. The computation isolates a genuine long-tag signed contribution that survives a real Gaussian covariance contraction in a controlled block. No native e_a or physical finite g² coefficient.

## Exact executable (inline Python, read-only environment)
```python

import numpy as np,itertools as it,contextlib,io
from scipy.linalg import eigh,block_diag
from numpy.polynomial.hermite import hermgauss
src="import numpy as np,itertools as it\nfrom scipy.linalg import eigh,block_diag\nN=2;V=16;nf=64;ng=4\nco=list(it.product(range(2),repeat=4)); ix={x:i for i,x in enumerate(co)}\nI2=np.eye(2);z=np.zeros((2,2));pa=[np.array([[0,1],[1,0]]),np.array([[0,-1j],[1j,0]]),np.diag([1,-1])]\nG=np.array([np.block([[z,1j*s],[-1j*s,z]]) for s in pa]+[np.block([[z,I2],[I2,z]])]);Ga=G[0]@G[1]@G[2]@G[3];I=np.eye(4)\npp=(I+Ga)/2;pm=(I-Ga)/2;fp=np.where(np.tile(np.diag(pp).real,V)>.5)[0];gm=np.where(np.diag(pm).real>.5)[0];GF=np.kron(np.eye(V),Ga);PM=np.kron(np.eye(V),pm)\nact={((0,0,1,1),1):(0,_amp[0]),((0,1,1,1),0):(1,_amp[1])}\ndef nb(x,a):\n y=list(x);y[a]=(y[a]+1)%2;return tuple(y),(-1 if x[a]==1 else 1)\ndef add(D,t,M):\n if t in D:D[t]+=M\n else:D[t]=M.copy()\ndef agg(D):return sum(D.values(),start=np.zeros_like(next(iter(D.values()))))\ndef jd(A):return [{k:a.conj().T for k,a in d.items()} for d in A]\ndef jm(A,B):\n C=[{} for _ in range(3)]\n for n in range(3):\n  for i in range(n+1):\n   for a,x in A[i].items():\n    for b,y in B[n-i].items():add(C[n],a|b,x@y)\n return C\nH0=3*GF.copy();H1={};H2={}\nfor x in co:\n u=slice(4*ix[x],4*ix[x]+4)\n for a in range(4):\n  y,s=nb(x,a);v=slice(4*ix[y],4*ix[y]+4);A=-.5*s*Ga@(I-G[a]);B=-.5*s*Ga@(I+G[a])\n  H0[u,v]+=A;H0[v,u]+=B\n  if (x,a) in act:\n   j,c=act[x,a];t=(1<<ix[x])|(1<<ix[y])|(1<<(V+j));h=np.zeros((nf,nf),complex);h[u,v]+=1j*c*A;h[v,u]-=1j*c*B;add(H1,t,h)\n   h=np.zeros((nf,nf),complex);h[u,v]-=.5*c*c*A;h[v,u]-=.5*c*c*B;add(H2,t,h)\nev,U=eigh(H0);f=(ev>0).astype(float);P0=U[:,f>0]@U[:,f>0].conj().T;d=ev[:,None]-ev[None,:];F=np.divide(f[:,None]-f[None,:],d,out=np.zeros_like(d),where=abs(d)>1e-9)\nD=ev[:,None,None]-ev[None,None,:];F2=np.divide(F[:,:,None]-F[None,:,:],D,out=np.zeros((nf,nf,nf)),where=abs(D)>1e-9)\nfor i in range(nf):\n for j in np.flatnonzero(abs(ev[i]-ev)<1e-9):F2[i,:,j]=np.divide(-F[i],ev[i]-ev,out=np.zeros(nf),where=abs(ev[i]-ev)>1e-9)\nP1={};P2={};HH={}\nfor t,h in H1.items():\n h=U.conj().T@h@U;HH[t]=h;add(P1,t,U@(F*h)@U.conj().T)\nfor t,h in H2.items():add(P2,t,U@(F*(U.conj().T@h@U))@U.conj().T)\nfor t,h in HH.items():\n for u,k in HH.items():add(P2,t|u,U@np.einsum('ikj,ik,kj->ij',F2,h,k,optimize=True)@U.conj().T)\nprint('projection residuals',np.max(abs(agg(P1)-P0@agg(P1)-agg(P1)@P0)),np.max(abs(agg(P2)-P0@agg(P2)-agg(P2)@P0-agg(P1)@agg(P1))))\nassert np.max(abs(agg(P2)-P0@agg(P2)-agg(P2)@P0-agg(P1)@agg(P1)))<1e-10\nS=[{},{},{}];paths=[]\nfor x in co:\n for order in it.permutations(range(4)):\n  p=[0]*4;tag=1;c=0.\n  for a in order:\n   if x[a]:\n    if (tuple(p),a) in act:\n     j,v=act[tuple(p),a];tag|=1<<(V+j);c+=v\n    p[a]+=1;tag|=1<<ix[tuple(p)]\n  M=np.zeros((ng,nf),complex);M[:,4*ix[x]:4*ix[x]+4]=I/96;paths.append((M,c))\n  add(S[0],0,M)\n  if c:add(S[1],tag,1j*c*M);add(S[2],tag,-.5*c*c*M)\ns0=agg(S[0]);K=s0@(np.linalg.inv(PM+GF@P0)-np.eye(nf))@s0.conj().T;Pc=Ga@(np.linalg.inv(I+K)-pm)\nassert np.max(abs(Pc@Pc-Pc))<1e-9\nR=[{},{},{}];M=[{},{},{}];NN=[{},{},{}]\nfor n in range(3):\n for t,s in S[n].items():\n  af=np.vstack([np.eye(nf)[fp] if n==0 else np.zeros((len(fp),nf)),s[gm]])\n  a=np.vstack([s.conj().T[fp],I[gm] if n==0 else np.zeros((len(gm),ng))])\n  add(R[n],t,np.concatenate([af,a],axis=1));add(M[n],t,(I-Pc)@a.conj().T);add(NN[n],t,a@Pc)\nQ=[{0:block_diag(P0,I-Pc)},{t:block_diag(a,np.zeros((4,4))) for t,a in P1.items()},{t:block_diag(a,np.zeros((4,4))) for t,a in P2.items()}]\nZ=jm(jm(R,Q),jd(R));g0=np.linalg.inv(agg(Z[0]));GG=[{0:g0},{},{}]\nfor t,a in Z[1].items():add(GG[1],t,-g0@a@g0)\nfor t,a in Z[2].items():add(GG[2],t,-g0@a@g0)\nfor t,a in Z[1].items():\n for u,b in Z[1].items():add(GG[2],t|u,g0@a@g0@b@g0)\nY=[{t:-a for t,a in x.items()} for x in jm(jm(M,GG),NN)]\ndef direct(e):\n h=3*GF.copy()\n for x in co:\n  u=slice(4*ix[x],4*ix[x]+4)\n  for a in range(4):\n   y,s=nb(x,a);v=slice(4*ix[y],4*ix[y]+4);c=act.get((x,a),(0,0.))[1]\n   h[u,v]+=-.5*s*np.exp(1j*e*c)*Ga@(I-G[a]);h[v,u]+=-.5*s*np.exp(-1j*e*c)*Ga@(I+G[a])\n s=sum(m*np.exp(1j*e*c) for m,c in paths);ev,u=eigh(h);p=u[:,ev>0]@u[:,ev>0].conj().T\n a=np.vstack([s.conj().T[fp],I[gm]]);r=np.concatenate([np.vstack([np.eye(nf)[fp],s[gm]]),a],axis=1)\n zz=r@block_diag(p,I-Pc)@r.conj().T\n return -(I-Pc)@a.conj().T@np.linalg.solve(zz,a@Pc)\nbase=direct(0.)\nprint('gaps',min(abs(ev)),min(np.linalg.eigvalsh(agg(Z[0]))),'paths',len(paths),'S tags',[len(x) for x in S],'Y tags',[len(x) for x in Y],'Y norms',[np.linalg.norm(agg(x)) for x in Y])\nassert np.max(abs(base-agg(Y[0])))<1e-11\nfor e in [.02,.01,.005]:\n a,b=direct(e),direct(-e);d1=(a-b)/(2*e);d2=(a+b-2*base)/(2*e*e)\n print('FD',e,np.linalg.norm(d1-agg(Y[1])),np.linalg.norm(d2-agg(Y[2])))\ndef read(a,m):return -np.trace(G[m][:2,2:].conj().T@a[:2,2:])/2\ndef n(t):return (t&((1<<V)-1)).bit_count()\nfull=np.array([read(agg(Y[2]),m) for m in range(4)])\nshort=np.array([sum(read(a,m) for t,a in Y[2].items() if n(t)<=3) for m in range(4)])\nlong=np.array([sum(read(a,m) for t,a in Y[2].items() if n(t)>3) for m in range(4)])\nassert np.max(abs(full-short-long))<1e-13\nprint('full',full,'short',short,'long',long)\nfor a in sorted({n(t) for t in Y[2]}):\n print('support size',a,'records',sum(n(t)==a for t in Y[2]),'axial',[sum(read(v,m) for t,v in Y[2].items() if n(t)==a) for m in range(4)])"
res=[]
for amp in [(1.,0.),(0.,1.),(1.,1.)]:
 env={'_amp':amp}
 with contextlib.redirect_stdout(io.StringIO()) as b:exec(src,env)
 res.append(env)
D1,D2,D12=[e['Y'][2] for e in res]
co=res[0]['co'];ix=res[0]['ix'];nb=res[0]['nb'];G=res[0]['G'];Ga=res[0]['Ga'];I=res[0]['I'];fp=res[0]['fp'];gm=res[0]['gm'];Pc=res[0]['Pc'];P0=res[0]['P0'];V=16;nf=64
# Same root tree selection as preceding audit, excluding two original test edges.
original=[((0,0,0,0),0),((0,1,1,0),3)]
selected=[((0,0,1,1),1),((0,1,1,1),0)]
tree=set();seen={co[0]};queue=[co[0]]
for x in queue:
 for a in range(4):
  for s in [1,-1]:
   y,_=nb(x,a);edge=(x,a) if s==1 else (y,a)
   if y not in seen and edge not in original:tree.add(edge);seen.add(y);queue.append(y)
live=[(x,a) for x in co for a in range(4) if (x,a) not in tree];j={e:i for i,e in enumerate(live)}
B=np.zeros((96,len(live)));r=0
for x in co:
 for a,b in it.combinations(range(4),2):
  for edge,w in [((x,a),1),((nb(x,a)[0],b),1),((nb(x,b)[0],a),-1),((x,b),-1)]:
   if edge in j:B[r,j[edge]]+=w
  r+=1
Q=np.zeros((4,len(live)))
for edge,k in j.items():Q[edge[1],k]=1/16
H=B.T@B+Q.T@Q;C=np.linalg.inv(H);sel=[j[e] for e in selected];cs=C[np.ix_(sel,sel)]
print('rooted Gaussian full 49 gap',np.linalg.eigvalsh(H)[0],'selected marginal',cs,'tree edges',len(tree))
alltags=set(D1)|set(D2)|set(D12);zero=np.zeros((4,4),complex)
A={t:cs[0,0]*D1.get(t,zero)+cs[1,1]*D2.get(t,zero)+cs[0,1]*(D12.get(t,zero)-D1.get(t,zero)-D2.get(t,zero)) for t in alltags}
def read(a,m):return -np.trace(G[m][:2,2:].conj().T@a[:2,2:])/2
def n(t):return (t&((1<<V)-1)).bit_count()
agg=sum(A.values(),zero.copy());full=np.array([read(agg,m) for m in range(4)])
short=np.array([sum(read(a,m) for t,a in A.items() if n(t)<=3) for m in range(4)])
long=np.array([sum(read(a,m) for t,a in A.items() if n(t)>3) for m in range(4)])
print('contracted tag counts',len(A),'norm',np.linalg.norm(agg),'full',full,'short',short,'long',long)
for k in sorted({n(t) for t in A}):
 print('size',k,'count',sum(n(t)==k for t in A),'read',[sum(read(a,m) for t,a in A.items() if n(t)==k) for m in range(4)])
assert np.max(abs(full-short-long))<1e-12
# Exact unexpanded graph on projected two-link Gaussian sample.
def direct(e,a,b):
 act={selected[0]:a,selected[1]:b};h=3*np.kron(np.eye(V),Ga).copy()
 for x in co:
  u=slice(4*ix[x],4*ix[x]+4)
  for m in range(4):
   y,s=nb(x,m);v=slice(4*ix[y],4*ix[y]+4);c=act.get((x,m),0.)
   h[u,v]+=-.5*s*np.exp(1j*e*c)*Ga@(I-G[m]);h[v,u]+=-.5*s*np.exp(-1j*e*c)*Ga@(I+G[m])
 ss=np.zeros((4,nf),complex)
 for x in co:
  for order in it.permutations(range(4)):
   here=[0]*4;c=0.
   for m in order:
    if x[m]:c+=act.get((tuple(here),m),0.);here[m]+=1
   ss[:,4*ix[x]:4*ix[x]+4]+=I*np.exp(1j*e*c)/96
 ev,u=eigh(h);p=u[:,ev>0]@u[:,ev>0].conj().T
 aa=np.vstack([ss.conj().T[fp],I[gm]]);rr=np.concatenate([np.vstack([np.eye(nf)[fp],ss[gm]]),aa],axis=1)
 zz=rr@block_diag(p,I-Pc)@rr.conj().T
 return -(I-Pc)@aa.conj().T@np.linalg.solve(zz,aa@Pc)
base0=direct(0.,0.,0.);nodes,w=hermgauss(5);chol=np.linalg.cholesky(cs)
for e in [.04,.02,.01]:
 out=np.zeros((4,4),complex)
 for i,k in it.product(range(5),repeat=2):
  a,b=chol@(np.sqrt(2)*np.array([nodes[i],nodes[k]]))
  out+=w[i]*w[k]/np.pi*direct(e,a,b)
 c=(out-base0)/e**2
 print('GH5x5 eps',e,'matrix error',np.linalg.norm(c-agg),'full read',[read(c,m) for m in range(4)])

```
Run with OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1. Input script is embedded verbatim in the source string and runs three polarized jets. Signed /root/944_ward_scope.