# Nonzero principal gauge-Hessian contraction for the ideal cubic cutoff response

27 December 2026 UTC. Signed 947_breaking_scope. Research only; no grade/repo writes. This is an actual exact principal short-distance signed contraction calculation, not the full renormalized compact Schur coefficient, an integrated instanton amplitude, or an interacting lattice result. Inputs: E₂ smooth artifact in np-cubic-one-instanton-cutoff-fluctuation-selection-dec27.md, core Hessian diagnostic np-cubic-semiclassical-core-Hessian-mode-diagnostic-dec27.md, BPST SS/SC formulas primary Schäfer hep-ph/0003290v3 §III (10)–(11). Ideal anti-BPST local geometry, occupied right Weyl zero modes; regular smooth projector/Green prescription with actual elliptic gauge-fixed normal Hessian on local fluctuations. On R⁴, embedded threshold kernel/IR collective prescription remains a separate condition; compact glued torus can have nonzero base cubic rank and additional terms.

## 1. Explicit spin/color conventions

Let J=iσ₂=[[0,1],[-1,0]], σ_μ=(iσ₁,iσ₂,iσ₃,I), Euclidean orientation 1234. Left derivative of a lower dotted spinor uses L_μ=σ_μ J, its inverse principal block Lbar_μ=−J σ_μ†. Thus L_μ Lbar_ν+L_ν Lbar_μ=2δ_μν, and similarly opposite. Use t_a=−iσ^a/2, [t_a,t_b]=ε_{abc}t_c. Right occupied SS symmetric color-spin matrices P^a=σ^a J. At instanton center x=0 the two SS columns have constant c_SS P^a (positive radial normalization factor in this declared basis). The SC modes are
 v^a_γ(z)=c_SC P^a M_κ e_γ z_κ +O(|z|³), M_κ=−J σ_κ^T,
with real coordinate z, SC parameter index γ=1,2, c_SC nonzero radial normalization constant at center. Exact Gaussian-integer calculation below verifies Σ_μ L_μ P^a M_μ=0 for each color, as required of free-leading harmonic Weyl jet. This is the primary BPST tensor formula with raised dotted column; phases/normalizations are declared here rather than assumed from native q definitions.

Define F_{++}=Σ_{ρ<ν} f_{ρν}F_{ρν}, f_{ρν}=det(row_+ σ_ρ,row_+ σ_ν). Nonzero entries f13=1, f24=−1, f14=f23=−i; thus it is selfdual for orientation 1234. A linear fluctuation δF++=Σ_{ρν} f_{ρν}∂_ρ a_ν plus lower covariant terms. Highest-spin right cubic local source T̄=ε_{abc} Ξ^a_+ Ξ^b_+ Ξ^c_+=6 Ξ^1_+ Ξ^2_+ Ξ^3_+ (the plus label here is in occupied right spin frame, not left supercharge). The two SS plus-color columns u=(−1,i,0), w=(0,0,1), so their cofactor l_actual=u×w=(i,1,0)=i l₀, l₀=(1,−i,0). Derivative of the cubic local wedge has two SS forms and one SC response:
 t₁=6 c_SS² η₁∧η₂∧ Σ_c (l_actual)_c δv^c_SC,+
with ordered SS then SC variables, up to the fixed original reflection/source phase. Reordering a one-SC-form e before these two SS forms takes two swaps, sign +. SC exterior pairing is det(e_SC,t_SC), not a Hermitian scalar.

## 2. Principal local gauge and Dirac Green kernels

At anti-BPST center A(0)=0 in regular/radial frame and metric flat. Gauge-fixed Yang–Mills Hessian principal covariance for connection fluctuation a is δ^{ab}δ_{μν} Δ(y−z), Δ=1/(4π² |y−z|²), with action convention S=½∫Σ_{μ<ν,a} F², linear amplitude A=A0+g a and usual Feynman gauge fix. Pure-gauge longitudinal covariance terms drop from linear curvature curl, and t₁ at the ideal rank-zero cubic is gauge invariant (pure gauge variation of all zero modes rotates local color tensors; SC vanishes at x=0). An equivalent gauge-slice principal covariance gives same answer. This is the full local principal symbol of the actual ASD-core fluctuation Hessian, not selected arbitrarily correlated modes.

Free Weyl inverse R_D(x)=−Lbar_λ∂_λΔ(x)=Lbar_λ x_λ/(2π²|x|⁴). Kernel variation δv=−R_D γ ad(a) v therefore at x=0 has leading term
 δv^c_+(0)= +(c_SC/(2π²))∫ dz ε_{cab} row_+[Lbar_λ L_ν P^b M_κ] ζ z_λ z_κ/|z|⁴ · a_ν^a(z).
Sign follows x−z=−z and minus in kernel response. In a compact smooth projector/Green prescription, finite-rank zero-mode projection adds smooth kernels; local singular principal above unchanged. The actual Green kernel at centered radial gauge has next O(r^-1) instead of r^-2, as in prior audit. The gauge Hessian is Laplace-type in a local Feynman gauge; boundary/collective corrections smooth in interior, principal δΔ unchanged. The statement is a local asymptotic of a regular elliptic response, not existence of an unqualified inverse on the R⁴ threshold kernel.

At y=r e₄, leading linear cutoff row e₁ on SC modes arises from the second average term of E₂:
 e₁^a(y)=(c_SC/2) Σ_μ ∂_μ² δF_{++}^a(y) row_+[L_μ P^a M_μ] + lower-in-r contributions,
where dot contraction to left plus is row L_μ and color a contracted with δF^a. Terms δF K₁Δv and ∂δF ∂²v have bounded/vanishing coefficients at center and fewer derivatives on the gauge fluctuation.

The required free convolution is
 C_{λκ}(y)=∫ dz Δ(y−z) z_λ z_κ/|z|⁴ = ⅛[y_λ y_κ/r²−δ_{λκ} log r]+irrelevant polynomial.
For precise distribution regularization, Δ Fourier=1/p² and z_λ z_κ/r⁴=½(δλκ/r²−∂λ[z_κ/r²]), locally integrable. Its Fourier transform away from p=0 is 2π²δλκ/p²−4π² pλpκ/p⁴. Product with 1/p² can be extended at p=0 by the usual logarithmic fundamental solution; inverse Fourier 1/p⁴=−log r/(8π²), 1/p⁶=r²(log r−3/4)/(64π²) up to harmless smooth/polynomial ambiguities (the latter explicit c solves the Laplacian relation). Then C=2π²δ F^-1(p^-4)+4π²∂λ∂κ F^-1(p^-6), yielding the stated singular expression. IR cutoff or local cutoff in z changes only smooth/lower singular terms near y=0; triple derivatives remove the displayed polynomial ambiguity. At nonzero separation the distribution derivative is ordinary smooth derivative.

Thus ideal leading e₁∧t₁ principal Hessian contraction, divided by common radial factors, is an exact finite spin-color sum over
 Σ_{μρνλκabc} ε_{cab} (l_actual)_c fρν det(row L_μ P^a M_μ, row Lbar_λ L_ν P^b M_κ) ∂_μ²∂_ρ [8C_{λκ}](e₄).
All indices run over 4 coordinates and 3 colors; no arbitrary covariance in this sum.

## 3. Exact integer checker and result

Two independent derivative computations gave same table (cubic Taylor of yλyκ/r²−δ log r, and analytic derivative table below). Use zero-based indices 0,1,2,3 in code; 3=time e₄. The analytic table at y=e₄, X_{λκ;j}=δλjδκ4+δκjδλ4:
 - μ=4, ρ=4: −2 δλκ;
 - μ=4, ρ=j spatial: +2 X_j;
 - μ=i spatial, ρ=4: −4δλiδκi+4δλ4δκ4+2δλκ;
 - μ=i, ρ=j spatial: −2X_j−4δij X_i.
At y=r e₄ the derivative scales r^-3. All entries exact real integers.

Executable JavaScript, no libraries, integer pairs for complex Gaussian integers:

```javascript
const z=[0,0], o=[1,0], ii=[0,1], mi=[0,-1];
const add=(a,b)=>[a[0]+b[0],a[1]+b[1]], neg=a=>[-a[0],-a[1]];
const mul=(a,b)=>[a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]];
const sc=(a,s)=>[a[0]*s,a[1]*s], cj=a=>[a[0],-a[1]];
const MM=(A,B)=>A.map(r=>B[0].map((_,j)=>r.reduce((s,x,k)=>add(s,mul(x,B[k][j])),z)));
const tr=A=>A[0].map((_,j)=>A.map(r=>r[j])), dag=A=>tr(A).map(r=>r.map(cj));
const NM=A=>A.map(r=>r.map(neg)), row=A=>A[0];
const det=(a,b)=>add(mul(a[0],b[1]),neg(mul(a[1],b[0])));
const J=[[z,o],[[-1,0],z]], Id=[[o,z],[z,o]];
const pauli=[[[z,o],[o,z]],[[z,mi],[ii,z]],[[o,z],[z,[-1,0]]]];
const sig=pauli.map(A=>A.map(r=>r.map(x=>mul(ii,x)))).concat([Id]);
const L=sig.map(s=>MM(s,J)), Lb=sig.map(s=>MM(NM(J),dag(s)));
const P=pauli.map(s=>MM(s,J)), M=sig.map(s=>MM(NM(J),tr(s)));
const zeroMat=A=>A.flat().every(x=>x[0]===0&&x[1]===0);
for(const p of P){
 const x=L.map((l,i)=>MM(MM(l,p),M[i])).reduce((A,B)=>A.map((r,i)=>r.map((x,j)=>add(x,B[i][j]))));
 if(!zeroMat(x))throw Error("SC leading Dirac constraint");
}
const d=(a,b)=>+(a===b), X=(la,ka,j)=>d(la,j)*d(ka,3)+d(ka,j)*d(la,3);
const Der=(m,r,la,ka)=>m===3?(r===3?-2*d(la,ka):2*X(la,ka,r)):
 (r===3?-4*d(la,m)*d(ka,m)+4*d(la,3)*d(ka,3)+2*d(la,ka):-2*X(la,ka,r)-4*d(m,r)*X(la,ka,m));
const eps=(a,b,c)=>a===b||a===c||b===c?0:((b-a+3)%3===1?1:-1);
const fs=sig.map(s=>sig.map(t=>det(row(s),row(t))));
for(const l of [[[1,0],[0,-1],[0,0]],[[0,1],[1,0],[0,0]]]){
 let total=z, byMu=[];
 for(let m=0;m<4;m++){
  let mt=z;
  for(let r=0;r<4;r++)for(let n=0;n<4;n++)for(let la=0;la<4;la++)for(let ka=0;ka<4;ka++){
   const dv=Der(m,r,la,ka);if(!dv)continue;
   for(let a=0;a<3;a++)for(let b=0;b<3;b++)for(let c=0;c<3;c++){
    const ep=eps(c,a,b);if(!ep)continue;
    const er=row(MM(MM(L[m],P[a]),M[m]));
    const tt=row(MM(MM(MM(Lb[la],L[n]),P[b]),M[ka]));
    mt=add(mt,sc(mul(mul(l[c],fs[r][n]),det(er,tt)),dv*ep));
   }
  }
  byMu.push(mt);total=add(total,mt);
 }
 console.log({l,total,byMu});
}
```

Actual original cubic-Taylor run with l₀ gave total (0,64), by μ (0,32),(0,32),(0,−48),(0,48). Independent closed derivative-table run with l_actual gave total (−64,0), by μ (−32,0),(−32,0),(48,0),(−48,0). Thus the principal coefficient is manifestly not zero. In the above declared frame restore derivative 1/8, E row factor 1/2, free Dirac inverse factor 1/(2π²), cubic factor6 and two SS/two SC radial coefficients:
 ** Q_principal(r e₄)=−12 c_SS² c_SC² /(π² r³). **
The sign is for the exact declared source order/color convention; a different reflection or physical source normalization may multiply it by a fixed phase. Nonvanishing is invariant under nonzero source phase. Actual smooth cutoff factor a², Gaussian fluctuation g², classical instanton weight and mass-normalization factors have not been included in this scalar. Dimensions: c_SS carries physical wavefunction dimension 2, c_SC is derivative profile coefficient dimension3; c_SS² c_SC² r^-3 has dimension13, consistent with a² cutoff artifact times degree-four curvature/spinor source, after appropriate profile convention.

## 4. Short-distance principal dominance and smearing

At ideal ASD center with SC modes vanishing linearly, leading E₂ third-derivative-in-a term above is order r^-3 after covariance. The δF K₁Δv term has one gauge derivative and bounded coefficient (SC linear + cubic correction); its convolution is at worst r^-1. The ∂δF∂²v term has two gauge derivatives and coefficient O(r), giving at worst r^-1. Corrections in ∇v from SC jet cubic and connection O(r) likewise O(r²) multiplying third-derivative singularity, so lower. Commutator terms in covariant derivatives at y replace some derivatives by connection O(r) or curvature O(1), also lower order. Local free principal Green expression is enough for the coefficient of r^-3.

Remainder justification in local smooth elliptic parametrix: gauge Green is order−2 with constant flat principal, Dirac Green order−1; terms beyond principals lower symbol order by at least one. With multiplication by SC v(z) vanishing linearly at x=0, the leading order0 differentiated composition loses one singular degree, giving kernel order r^-3. Lower symbols with the same vanishing multiplier or Taylor remainder lose at least another degree; at radial center first-order connection vanishes, giving still stronger gain. Smooth kernel/projector or distant cutoff contributions have no singularity of this order. Equivalently insert smooth cutoffs near x,y into the explicit convolution and count homogeneous kernels under z=r z̃; replacing free gauge kernel r^-2 by lower parametrix term r^-1 and retaining SC O(r) gains r, replacing Dirac r^-3 by O(r^-1) gains r², and coefficient corrections above lower singularity. Differentiating under this homogeneous counting is interpreted distributionally via local pseudodifferential parametrix, so no illegal differentiation of non-integrable raw pointwise derivatives. The stated principal coefficient is local, independent of IR boundary condition provided the elliptic Green prescription is regular.

To make a separated profile test choose normalized smooth nonnegative bumps near x=0 and y=r e₄, each radius δ r with fixed sufficiently small δ>0 (supports disjoint). For a strictly BPST-centered point calculation, moving cubic center by O(δ r) changes leading local jets and can introduce terms proportional its now nonzero SC value O(δ r); their homogeneous singular scale is likewise r^-3 but coefficient continuous in δ and approaches computed center as δ→0. The principal scalar kernel at separated arguments is smooth away diagonal. Thus choose δ small enough to retain the nonzero leading complex phase with sign in this convention; integrate normalized profile products. One can alternatively keep y and x pointwise and then smear at fixed r. This is a legitimate separated **short-distance** response r→0 relative to fixed instanton scale ρ (or work rescaled ρ=1), not a collective position integral over arbitrary x0. The physical local source scheme/composite renormalizations and full Schur subtraction are not established by this local singularity.

## 5. Compact core and physical caveats

For fixed smooth glued compact torus with small ρ, the rescaled SS/SC kernel frame and all fixed local jets approach ideal BPST at the core by previous exact projection + elliptic proof. The **local singular coefficients** of the e_i∧t_j cross term are polynomial expressions in these jets and universal principal/subprincipal local symbols. The ideal r^-3 coefficient above is therefore a nonzero limit of the corresponding rescaled local coefficient as torus BPST core improves, even though the glued kernel may have nonzero SC evaluation at center and hence additional r^-4 singular/base terms. This local coefficient statement does not require a uniform global Green smooth remainder in ρ; smooth remainder affects only lower local singular terms. It does not by itself identify complete normalized compact g² coefficient: glued t₀ may nonzero, E_{ij}×t₀ and measure/cubic-action terms must be kept and their local renormalization justified. The Schur subtraction against matched derivative current is yet another actual same-history Gram operation. In the exactly matched descendant domain the independent cubic result is zero by the existing Ward theorem; this computed primitive higher-raw cutoff response cannot override it.

Gauge orientation and topological sign: color-invariant exterior pairing survives collective global color rotation; phase fixed by the lifted kernel and Pfaffian orientation. Rotation allows relevant spin-3/2 separated tensor; a special polarization can zero particular component, but the explicitly matched principal component above is nonzero. Integration over instanton center/size and actual Hessian along full physical gauge modes, higher action/measure terms, and same-history normalization can produce other contributions or cancellation. No full integrated semiclassical or nonperturbative coefficient, no numerical lattice run and no grade change.

Signed 947_breaking_scope.
