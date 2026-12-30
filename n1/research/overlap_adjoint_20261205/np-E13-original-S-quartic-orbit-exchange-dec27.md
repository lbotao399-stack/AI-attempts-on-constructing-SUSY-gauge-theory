# Original S-current raw quartic exchange: same-root reduction and literal finite overlap orbit test

Independent /root/947_breaking_scope, Dec27 UTC. Donor December8 double_current_legendre_contacts_dec08.md blob b7e0a3ef6ad909ba5007fa9b676501a9a087f98a §§3–4, original S formula (1), left source map (9)–(12), exact quartic coefficient and factor192 in §4; Marked identity 42e7bd87deb31f5a72dc61563e70c0e81b69614a (4),(5)–(9), §5. Prior exact pair matching note np-E13-old-new-current-pair-explicit-matching-dec27.md (all old/source pins therein). December8 already established quartic first possible degree; here we identify smallest same-root contraction and evaluate it on the literal raw overlap stencil, a nonzero numerical diagnostic. NO grade, no remote write, no interacting or continuum identification.

## 1. Exact raw source reduction

For a nonsingular fixed gauge configuration, integrate Gaussian Majorana with C D and independent block noise. Let P=−(CD)^−1=−D^-1 C^-1 be raw FIELD order contraction (cf Words, Marked identity sign). Let L_b=b^-1/2 Q_b (root-covariant path average) and write raw block field covariance A=L_b P L_b^T plus field-order noise. Let B_i=U_i P L_b^T for physical linear raw current row U_i (original S uses actual clover/gamma, normalized current would also use actual fitted inverse and profile). On every four-row degree use the undivided bordered Pfaffian to read the coefficients when D singular; the following normalized expression at fixed nonsingular U is shorthand for that polynomial before gauge integration.

With invariant gauge-source weight and independent adjoint rotations at every measured root, average B_i=0. Consequently denominator quadratic term does not contribute to the first nonzero cubic in m_i(η)=⟨O_i⟩_{η}; its coefficient for ordered source triple j<k<l is the integrated Pf times
B_ij A_kl−B_ik A_jl+B_il A_jk,
divided by the total positive vacuum body (not Pf at each configuration). This field-order Pf pairing has plus sign in m_i because three-source rearrangement contributes − and moving the initial odd O_i across three η contributes −. Only same-root triples survive independent root rotations. Exact Haar moment ∫R_ia R_jb R_kc=ε_ijk ε_abc/6, so the averaged cubic tensor is ε_color times symmetric spin tensor
T_i,stu=(1/6) ε_abc (B_i,sa A_tb,uc−B_i,tb A_sa,uc+B_i,uc A_sa,tb).
Scalar/color-diagonal noise contributes zero to this projection. Nontrivial contribution requires color-antisymmetric, spin-symmetric part of the actual block covariance, correlated with current–block row. No independent fine-site color averaging allowed because the curvature and paths rotate together.

At zero marks the source derivative matrix K=∂η φ has body K=−A_avg (precise row k,col j=∂_{η_j}φ_k, donor (10)). Inverse L=K^-1. The normalized m_i starts cubic, so ∂η m_i at η=Lφ begins degree2, and exchange E_ij=(∂η m_i)^T L (∂η m_j) begins degree4. All higher maps/covariances only affect degree6+. K is block diagonal in unframed root sites by gauge invariance; at a coefficient with four φ indices of one root, only inverse Hessian entries at that root are required. The donor factor192 bounds E4 by cubic inputs; obtaining uniform actual N cubic inputs still missing.

For same-root projected tensor T3_{i,j,k,l}=epsilon_{color(j),color(k),color(l)} T_{i,spin(j),spin(k),spin(l)}, define M_{i,j,c,d}=sum_ab T3_{i,j,a,b} L_ac L_bd, c<d. Then quartic coefficient for c1<c2<c3<c4 is sum over ordered 2+2 splits with shuffle sign of sum_jk M_{i,j,c_a,c_b} L_jk M_{i',k,c_e,c_f}. It is antisymmetric in mark pair because L skew and degree2 exterior factors commute.

## 2. Actual finite raw orbit-conditional computation (not full gauge ensemble)

Use existing literal overlap pilot pilot_overlap_gauge_neutral_v2.py SHA256 6a7211d72446b89c64fe84aed0508801bd96141ca633ac9979d33f8840cd9e23. All-antiperiodic spin 2^4, periodic SU(2), clover all four leaves, Wilson massless overlap from Hermitian sign, native C^−1=diag(ε,−ε) in spin. β=4, g=1, a=1 lattice units. h=b=1 raw λ, no noise, one measured root at x=0; small finite algebra test not the physical b→∞ regime or volume restrictions of donor RG theorem. Sample one deterministic near-identity gauge link configuration via seed13 rotation angle uniform ±0.0004, then integrate its *entire gauge orbit* only, no claim the orbit distribution equals gauge weight. Pfaffian constant on orbit and cancels from conditional expectation; gauge symmetry exactly projected by Haar moment (and checked independently by 24 signed proper permutation cubature, exact for tensor degree3). The physical current is native S without renormalized mixing, explicit gamma(F) gamma_mu.

Output: Wilson gap 3.604700321314749, largest raw clover row entry 1.4480768580936508e−7; raw local covariance skew residual7.77e−16. Largest 24-component T 1.1926778480624763e−12; maximal S cubic 1.828584692986468e−12 (row14 spin indices 0,0,2), symmetric spin residual8.03e−24. K min singular0.9999999999999994, skew residual2.22e−16. Maximum quartic exchange at S rows2,3 (μ=0, spins2,3 in 0-based indexing), φ slots(0,1,3,4) spin-major color, coefficient 1.1693469078073573e−23−2.0497407235975052e−35 i, antisymmetric mark residual2.96e−39. Direct cubic tensor twirl independent errors7.07e−28,6.39e−28,1.09e−27 at S rows0,1,14. This shows actual finite nonzero numerical signal with exact contraction formulas and Haar cubature; no interval-certified sign, no physical expectation, no uniform cutoff bound. Noise-only retained t(N) exchange vanishes by Marked identity; example is not a contradiction.

Reproduction script (read-only command, no file alterations):
```python
import sys
sys.path.insert(0,'.')
import pilot_overlap_gauge_neutral_v2 as m
import numpy as np,itertools
rng=np.random.default_rng(13)
U={k:m.rand_r(rng,.0004) for k in m.lkeys}
D,gap,*_=m.build(U)
P=-np.linalg.solve(D,m.Ci) # raw field order
x=(0,0,0,0)
R=m.rows(U,x,4); i0=12*m.idx[x]
A=P[i0:i0+12,i0:i0+12]; B=R@P[:,i0:i0+12]
eps=np.zeros((3,3,3))
for p in itertools.permutations(range(3)):
    eps[p]=(-1)**sum(p[i]>p[j] for i in range(3) for j in range(i+1,3))
T=np.zeros((24,4,4,4),complex)
for a,b,c in itertools.product(range(4),repeat=3):
    x=B[:,3*a:3*a+3]; y=B[:,3*b:3*b+3]; z=B[:,3*c:3*c+3]
    T[:,a,b,c]=(np.einsum('ijk,si,jk->s',eps,x,A[3*b:3*b+3,3*c:3*c+3])-np.einsum('ijk,sj,ik->s',eps,y,A[3*a:3*a+3,3*c:3*c+3])+np.einsum('ijk,sk,ij->s',eps,z,A[3*a:3*a+3,3*b:3*b+3]))/6
Smat=np.zeros((16,24),complex)
for mu in range(4):
    for ip,(rho,sigma) in enumerate(m.planes):
        Smat[4*mu:4*mu+4,4*ip:4*ip+4]=m.G[rho]@m.G[sigma]@m.G[mu]
T=np.einsum('ij,jabc->iabc',Smat,T)
T3=np.einsum('labc,ijk->laibjck',T,eps).reshape(16,12,12,12)
K=-np.kron(np.einsum('aibi->ab',A.reshape(4,3,4,3))/3,np.eye(3))
L=np.linalg.inv(K)
pairs=list(itertools.combinations(range(12),2))
quad=list(itertools.combinations(range(12),4))
row={x:i for i,x in enumerate(pairs)}
M=np.einsum('sjab,ac,bd->sjcd',T3,L,L)
M=np.stack([M[:,:,a,b] for a,b in pairs],axis=-1)
E=np.einsum('iar,ab,jbs->ijrs',M,L,M)
Y=np.zeros((16,16,len(quad)),complex)
for j,z in enumerate(quad):
    for u in itertools.combinations(range(4),2):
        a=tuple(z[i] for i in u); b=tuple(z[i] for i in range(4) if i not in u)
        sig=(-1)**sum(x>y for x in a for y in b)
        Y[:,:,j]+=sig*E[:,:,row[a],row[b]]
ind=np.unravel_index(np.argmax(abs(Y)),Y.shape)
print('T max',np.max(abs(T)), 'K min sv',np.linalg.svd(K,compute_uv=False)[-1])
print('quartic maximal',ind[:2],quad[ind[2]],Y[ind],'anti mark',np.max(abs(Y+Y.swapaxes(0,1))))
rots=[]
for inds in itertools.permutations(range(3)):
    for sg in itertools.product((-1,1),repeat=3):
        o=np.zeros((3,3)); o[range(3),inds]=sg
        if np.linalg.det(o)>0: rots.append(np.kron(np.eye(4),o))
for j in [0,1,14]:
    v=Smat[j]@B; ts=[]
    for rr in rots:
        vv=v@rr.T; aa=rr@A@rr.T
        ts.append(np.einsum('i,jk->ijk',vv,aa)-np.einsum('j,ik->ijk',vv,aa)+np.einsum('k,ij->ijk',vv,aa))
    print('projection err',j,np.max(abs(np.mean(ts,axis=0)-T3[j])))
```

## 3. Actual missing analytic supplier

Need estimate complete undivided four-row gauge integral (one raw N mark, three measured ordinary rows) in actual joint hierarchy, including saturated kernel components and raw auxiliary/measure weights. Pointwise inverse formula cannot be used near D-kernel; Pf×projected contractions evaluated by bordered Pfaffians. The first actual nonzero case needs covariance of current–block row with block–block antisymmetric-color row; no estimate from independent root norm bounds alone. A uniform L1/variation bound on this exact projected four-row minor (plus fixed current normalization and inverse Hessian bound already donor) would bound exchange; convergence and nonzero limit of both inputs needed for nontrivial exchange. Original level-N contact row scales as U_i C^-1 b^-1/2 Q_b^T; naive coisometry loses a^-1 even before fit growth, and fine-site orbit rotations do not decorrelate curvature from path. The old centered pure-current #949 cannot supply this. Thus E13 remains HOLD, no physical Q correction extracted.