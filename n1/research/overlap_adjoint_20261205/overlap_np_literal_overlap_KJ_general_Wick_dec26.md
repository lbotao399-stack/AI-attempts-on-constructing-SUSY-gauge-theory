# General deterministic finite Wick formula (no odd-time cancellation)
Research-only, same donor sign and toron-fixed transverse Gaussian prescription as np-literal-overlap-KJ-deterministic-Wick-dec27.md. Generalized algorithm uses exact finite Wick identities evaluated with double precision; no MC, continuum or physical current claim.
 
## Formula
Let T=M_{pq}=K_p P_0(x,y) J_q, C_xp linear clover, C_yq linear clover, Γ gauge covariance after exclusion of gradients and harmonic torons. Define u=Γ C_xp^T, v=Γ C_yq^T. The tree scalar W0=Σ_{pqa} M_pq (C_xp A^a)(C_yq A^a). For translation/colour-invariant Y, Gaussian integration by parts gives
Cov(W0,Y)=3 Σ M_pq E[d_{u,0}d_{v,0}Y].
Here the directional derivatives in the same fixed colour (0) avoid cubic action mixed derivative: d_uv S1=0 since every color tensor is ε. Thus 1/2 Cov(W0,S1²)=3 Σ M_pq E[(d_u S1)(d_v S1)], with d_u S1 = Σ B_u[l,m] ε_{0bc} A_l^b A_m^c. B_u antisymmetric obtained by differentiating sparse Wilson plaquette triples in each slot; factor 1/2 in each ordered link pair. Wick contraction is 4 Σ B_u*(Γ B_v Γ^T).
Wilson quartic Hessian: for each ordered 4-link monomial (repeated positions have factorial weights), designate ordered two derivative slots (i,j), color0 in these slots and sum equal color b in remaining two slots (k,l). Contribution −2 ReTr(t_{c1}...t_{c4}) Γ_{lk} times u_i v_j, summed over all. Haar Hessian is u⋅v/6 for −log Haar. FP and Pf log Hessians from Q2(u,v), D2(u,v) as mixed directional coefficients, not half; strip spin/site colour and use Tr_color(ad^0)^2=−2. For logPf 1/2 cancels factor2. Cross-check full 384×384 matrices below.
Source-only F2 P0 F0: 3 Σ M_pq E[d_v F2^0(x)_p]. Expand cubic clover in signed 3-link monomials with repetitions factorial weights. Designate one derivative slot i color0, remaining slots common b; coefficient i Trσ0(Q−Q†)/8, contracting Γ remaining pair. F0 P0 F2 analogous. F1 P0 F0 against S1: all-cross 6 pairings and color factor 6 sgnπ using prior B_x and B_y tensors. Internal P2: Gaussian expectation P2 block = −2 Σ_i p2ordered(f_i,f_i) for whitened link basis f_i, since sum_c ad^c ad^c=−2I; external F0 pairing gives 3 Σ Γ_{xp,yq} M_pq evaluated with that block. External P2 remains prior +6 term. All other formulas retained. Full normalized C2 formula unchanged. Collar dependence: in bare beta g²=4/β, donor β_eff=β+2κ, so collar contributes −κ/2 EW0 (Gaussian Euler degree2); effective-beta convention absorbs it.
 
## Output
2³×4, y=2e4: tree +0.01563209896201679, effective-beta C2 **−0.005428997938123058 + 6.1e−19 i**, corresponding bare-beta coefficient −0.005428997938123058−0.007816049481008395 κ. F2P0F0 and reverse each −.002335553178290694; F1P0F1 −.0005880075585921735; F1P1F0 and reverse +.000343291176465588 each; external P2 −.0000784363284819990; internal P2 −.00238242987764522; −W1 end S1 negligible; −W1 source S1=−.00010483431446749446. Normalized Wilson +.00254779053, Haar −.000880856370, FP −.000399400202, Pf +.0000594322983, S1² +.000382267886. On odd y=e4 the general code recovers −.00860909438174188 and all canceled terms individually vanish <3e−18.
Regression: independent full-color Pf/FP mixed polarization error2.17e−19; Wilson quartic monomial direct −15.90973554667193 vs −15.909735546671964; F2 directional monomial error8.33e−17; sparse S1 directional derivative error1.59e−16. Finite result not interval arithmetic. Not asymptotic or physical κ.
 
## Code
Append following to prior deterministic code, change y=(0,0,0,2). Runs from stdin, no external data:
```python

# GENERAL coefficient additions; no time parity assumption.
M=K0@P[0][np.ix_([12*ix[x]+3*j for j in range(4)],[12*ix[y]+3*j for j in range(4)])]@J0.T
def pathlinks(x0,path):
 out=[]
 for mu,sgn in path:
  v=nb(x0,mu,sgn);out.append((4*ix[x0 if sgn==1 else v]+mu,sgn));x0=v
 return out
def monomials(ls,n):
 for ids in itertools.combinations_with_replacement(range(len(ls)),n):
  fac=math.prod(ls[i][1] for i in ids)/math.prod(math.factorial(ids.count(i)) for i in set(ids))
  yield [ls[i][0] for i in ids],fac
tb=1j*p/2
def tprod(cs):
 q=e2
 for c in cs:q=q@tb[c]
 return q
# cubic curvature: E[d_v F2^a], scalar by SU2; trace along monomial 
c3slot=[]
for i in range(3):
 val=0.
 for b in range(3):
  cs=[b]*3;cs[i]=0
  q=tprod(cs);val+=(1j*np.trace(p[0]@(q-q.conj().T))/8).real
 c3slot.append(val)
def f2read(x0,v,k):
 val=0.
 for path in leaves(*planes[k]):
  for ls,fac in monomials(pathlinks(x0,path),3):
   for i in range(3):
    j,k2=[j for j in range(3) if i!=j]
    val+=fac*c3slot[i]*v[ls[i]]*cov[ls[j],ls[k2]]
 return val
c20=3*sum(M[i,j]*f2read(x,cov@LY[j],i)for i in range(6)for j in range(6))
c02source=3*sum(M[i,j]*f2read(y,cov@LX[i],j)for i in range(6)for j in range(6))
print("F2P0F0, F0P0F2",c20,c02source)
# P2 internal gauge contraction: sum ad^a ad^a=-2 I (already color-summed)
p2avg=-2*sum((p2ordered(Fbasis[:,i],Fbasis[:,i])for i in range(Fbasis.shape[1])),np.zeros((4,4),complex))
internal=3*np.sum((LX@cov@LY.T)*(K0@p2avg@J0.T))
print("P2 internal",internal)
# all-cross source-only cubic Wilson
triples=[]
for u0 in sites:
 for m,n in planes:
  ls=pathlinks(u0,leaves(m,n)[0])
  for ids in itertools.combinations(range(4),3):
   triples.append(([ls[i][0] for i in ids],-.5*math.prod(ls[i][1] for i in ids)))
BGX=[cov@b@cov for b in Bx];BGY=[cov@b@cov for b in By]
LXcov=LX@cov;LYcov=LY@cov
Wsource=0j
for ls,wt in triples:
 for perm in perms:
  i,j,k=[ls[t]for t in perm];sgn=levi[perm]
  # F1 at x: eps(b,c,a) with color slots b,c,a; F1 at y: a,b,c (cyclic)
  Wsource+=6*wt*sgn*(np.array([b[i,j]for b in BGX])@M@LYcov[:,k] + LXcov[:,k]@M@np.array([b[i,j]for b in BGY]))
print("W1 source S1",Wsource)
# W0 covariance for Gaussian variables of fixed color: 3 * sum M_pq E[d_u d_v Y]
# S2 Wilson Hessian color trace constants with external two fixed color0.
slots4=[]
for i,j in itertools.permutations(range(4),2):
 ct=0.
 for b in range(3):
  cs=[b]*4;cs[i]=cs[j]=0;ct+=-2*np.trace(tprod(cs)).real
 slots4.append((i,j,[k for k in range(4)if k not in (i,j)],ct))
HW=np.zeros((4*V,4*V))
for u0 in sites:
 for m,n in planes:
  for ls,fac in monomials(pathlinks(u0,leaves(m,n)[0]),4):
   for i,j,(k,l),ct in slots4:
    HW[ls[i],ls[j]]+=fac*ct*cov[ls[k],ls[l]]
# S1 derivative sparse antisymmetric matrix
def gradS1(u):
 h=np.zeros_like(cov)
 for ls,wt in triples:
  for i in range(3):
   j,k=(i+1)%3,(i+2)%3
   w=wt*u[ls[i]]/2;h[ls[j],ls[k]]+=w;h[ls[k],ls[j]]-=w
 return h
# FP spin/color stripped scalar, same-color generator trace -2
qi0=np.linalg.pinv(d.T@d)
def fpops(u,v):
 # directional quadratic mixed: Q2(u+v)-Q2(u)-Q2(v), no 1/2
 q1=np.zeros((V,V));q2=q1.copy();q1v=q1.copy()
 for x0 in sites:
  for m in range(4):
   l=4*ix[x0]+m;i=ix[x0];j=ix[nb(x0,m)]
   for a,sgn in [(i,1),(j,-1)]:
    for b in (i,j):
     q1[a,b]+=-sgn*u[l]/2;q1v[a,b]+=-sgn*v[l]/2
    for b,sgb in [(i,1),(j,-1)]:q2[a,b]+=sgn*sgb*u[l]*v[l]/6
 return -2*np.trace(qi0@q2-qi0@q1@qi0@q1v)
def pfhess(u,v):
 hu=spinH(u,True);hv=spinH(v,True);h2=spinH(u*v,False)
 su=div*hu;sv=div*hv
 s2=np.zeros_like(hu);s2[~opp]=-(sv@su+su@sv)[~opp]/(ss[:,None]+ss[None,:])[~opp]
 s2[opp]=(ssdif*h2-(hv@su+hu@sv-sv@hu-su@hv))[opp]/dif[opp]
 d1u=ch0@UU@su@UU.conj().T/2;d1v=ch0@UU@sv@UU.conj().T/2
 d2=ch0@UU@s2@UU.conj().T/2
 return -np.trace(is0@d2-is0@d1u@is0@d1v)
out=np.zeros(5,complex)
for i in range(6):
 u=cov@LX[i];Bu=gradS1(u)
 if np.linalg.norm(u)<1e-12:continue
 for j in range(6):
  v=cov@LY[j];Bv=gradS1(v)
  if np.linalg.norm(v)<1e-12:continue
  # Wilson + Haar - log FP - log Pf ; last entry +1/2 Hess S1^2 (d_uv S1=0)
  out+=3*M[i,j]*np.array([-u@HW@v,-u@v/6,fpops(u,v),pfhess(u,v),4*np.sum(Bu*(cov@Bv@cov.T))])
print("normalization Wilson,Haar,FP,Pf,S1^2",out)
total=c11+cross10+cross01+cross02+internal+c20+c02source-EWS-Wsource+sum(out)
print("GENERAL TOTAL effective-beta",total,"bare beta symbolic collar slope",-mean/2)
# directional verifications of Hessian implementation via deterministic Gaussian identities on arbitrary test vector
u=cov@LX[2];v=cov@LY[2]
print("test u,v norms",np.linalg.norm(u),np.linalg.norm(v))
# gradS1 check finite polarization using one color and arbitrary A
def sparseS1(A):
 return sum(wt*np.einsum('abc,a,b,c',levi,A[ls[0]],A[ls[1]],A[ls[2]])for ls,wt in triples)
delta=np.zeros_like(A);delta[:,0]=u
gpred=np.einsum('lm,bc,lb,mc',gradS1(u),levi[0],A,A)
print("S1 directional exact",gpred,(sparseS1(A+delta)-sparseS1(A-delta))/2)


# Independent full-color matrix mixed coefficient from u+v minus each.
def full_pf_fp(A):
 adt=np.einsum('lc,abc->lab',A,levi)
 h1=build(adt);h2=build(adt@adt/2)
 bb=U.conj().T@h1@U;cc=U.conj().T@h2@U
 s1=np.zeros_like(bb);s1[op]=ds[op]*bb[op]/de[op]
 s2=np.zeros_like(bb);s2[~op]=-(s1@s1)[~op]/(s[:,None]+s[None,:])[~op];s2[op]=(ds*cc-(bb@s1-s1@bb))[op]/de[op]
 d1=bigCh@U@s1@U.conj().T/2;d2=bigCh@U@s2@U.conj().T/2
 pff=.5*np.trace(I@d2-I@d1@I@d1/2)
 q1=np.zeros((3*V,3*V));q2=q1.copy()
 for x0 in sites:
  for m in range(4):
   b=adt[4*ix[x0]+m];i=ix[x0];j=ix[nb(x0,m)]
   for a,sgn in [(i,1),(j,-1)]:
    for w in (i,j):q1[3*a:3*a+3,3*w:3*w+3]+=-sgn*b/2
    for w,sgw in [(i,1),(j,-1)]:q2[3*a:3*a+3,3*w:3*w+3]+=sgn*sgw*(b@b)/12
 q1r=qq.T@q1@qq;q2r=qq.T@q2@qq
 return np.array([pff,np.trace(qi@q2r-(qi@q1r@qi@q1r)/2)])
ua=np.zeros_like(A);va=ua.copy();ua[:,0]=u;va[:,0]=v
pol=full_pf_fp(ua+va)-full_pf_fp(ua)-full_pf_fp(va)
print("full color Hessian check",pol,[pfhess(u,v),fpops(u,v)],np.max(abs(pol-[pfhess(u,v),fpops(u,v)])))
# Wilson quartic monomial direct check
val=0.
for u0 in sites:
 for m,n in planes:
  for ls,fac in monomials(pathlinks(u0,leaves(m,n)[0]),4):
   q=e2
   for l in ls:q=q@T[l]
   val+=-2*fac*np.trace(q).real
print("Wilson quartic monomial direct",val,sg[2],abs(val-sg[2]))
# curvature cubic monomial direct check
f3=np.zeros((6,3))
for i,(m,n) in enumerate(planes):
 for path in leaves(m,n):
  for ls,fac in monomials(pathlinks(x,path),3):
   q=e2
   for l in ls:q=q@T[l]
   f3[i]+=fac*np.array([(1j*np.trace(t@(q-q.conj().T))/8).real for t in p])
f3ref=rows(x)[2,np.arange(6)*4,12*ix[x]:12*ix[x]+3]
print("F2 monomial direct",np.max(abs(f3-f3ref)))

```
