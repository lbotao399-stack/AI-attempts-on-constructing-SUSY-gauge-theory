# Literal multistep Majorana normalization with an adaptive Gaussian reference

**Scope.** Original averaged-path Wilson–Majorana route, C10/C14/C17/C18 interface only. Scientific main input 2bc49aaff6fcbe8e9540c05a3938772989327073. Operator Li Botao; analytic derivation and exact arithmetic by a ChatGPT internal research lane. This is an all-depth identity and coefficient-norm inequality in a gauge-history reference, not a normalized physical pressure bound, not a different regulator, and not a score request.

## 1. What the November donor pays at every stop

Pin OpenAI-QCD-20261104@53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7:
- [Target/Tower.lean, lines 108–125](https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Target/Tower.lean#L108-L125): Run.Carried and Run.Actual keep the full density, with positive joint normalization at every level.
- [RG/History.lean, lines 86–99](https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/RG/History.lean#L86-L99): exact joint-integral conservation with a product of known positive wave-rescaling factors. This is an identity, not a fresh pressure estimate.
- [Reservoir/Pixels.lean, lines 41–51 and 60–77](https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Reservoir/Pixels.lean#L41-L77): the normalized state has Cvol=1; visible_ratio compares the original joint coefficient to that same joint denominator; active_step preserves the actual normalized law, and state_health transports its reflection property.
- [Reservoir/Norm.lean, lines 15–25](https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Reservoir/Norm.lean#L15-L25): planetary needs a full current-density coefficient-norm budget Stated(X_s) bounded by Globe.expo(A,c_s) on the *current* box, all-direction Healing, support margin, and an independently normed test. It is not a theorem that conservation transports the fresh coarse pressure budget. [Pressure/Runs.lean, lines 87–94, 122–135](https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Pressure/Runs.lean#L87-L135) explicitly assumes complex upper and reference lower budgets for the actual density after the specified accumulated scalar and selects a common real mass-ray point, not a prescribed Ward root.

The existing [exact reference transport](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2bc49aaff6fcbe8e9540c05a3938772989327073/n1/research/stage35_followup_20261124/kernel_normalization/exact_reference_transport.md), (4)–(9), has a fixed contact I/2 for a coisometric normalized block Q. [Physical gluino block](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2bc49aaff6fcbe8e9540c05a3938772989327073/n1/physical_gluino_block.md#L150-L165) uses one forest path per endpoint. The literal averaged-path [#157 kernel](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dcca26f87e9dd50114da3be53f0aa06591ec14cc/n1/research/cliff40_20261126/01/composed_kernel_and_gap.md), (1)–(7), has a convex average of orthogonal path transports at each endpoint. Its Q_s Q_s^T is only a contraction in general; replacing it by I would replace the matrix contact. The following repairs the *reference norm transport*, not the donor's physical pressure or all-direction reflection matching.

## 2. Exact adaptive reference at all stops

Fix a realized real compact gauge history h=(U_0,...,U_s), retaining all original gauge-kernel and forest variables; let π_s be the probability law of that history under the normalized original gauge kernels. The fermionic kernel is the original ratio-three Majorana kernel, with conditional mean Q_s λ_s/√3 and covariance C^-1/3; T denotes real transpose only. All covariance parameters below act on site/color and as identity on spin. Use an oriented normalized Gaussian reference with covariance A_s C^-1, starting with A_0=I/2, and update

    A_(s+1)(h,U_(s+1)) = (I + Q_s(h) A_s(h) Q_s(h)^T)/3.            (1)

Each Q_s is a contraction since each block is a mean of orthogonal transports with disjoint endpoint supports across coarse sites. Inductively I/3 ≤ A_s ≤ I/2. A_s is block diagonal at the current sites because an input site belongs to one output cell. The gauge reference law is positive; no Grassmann probability or sign-free physical law is asserted.

Normalize in each fiber by ξ_s=(2A_s)^(-1/2)λ_s. The oriented Jacobian exactly changes the normalization of the Gaussian; the canonical physical weight and source polynomial move by the inverse congruence, not by omission of a determinant. Both whitened marginals have covariance C^-1/2. Set

    M_s = A_(s+1)^(-1/2) Q_s A_s^(1/2)/√3,
    M_s M_s^T = I - A_(s+1)^(-1)/3 ≤ I/3.                          (2)

The cross-covariance with the orientation convention of #157 has block (M_s^T/2)C^-1. The exact backwards conditional is

    ξ_s = M_s^T ξ_(s+1) + ζ_s,
    Cov(ζ_s) = (I - M_s^T M_s) C^-1/2.                             (3)

One can verify (3) either by Gaussian completion or by multiplying the complete linear Grassmann source transforms from #157 (5); its mean, cross coefficient and all retained atom coefficients agree. Its covariance parameter lies in [I/3,I/2]. No inverse of D_W, no pointwise physical Pfaffian quotient, and no omission of any degree are involved. Equal old source tags are not renamed or factored out.

Let ρ_s(h,ξ_s;η) denote the complete original density relative to that history reference, and retain η in place through (3). This is an augmented bookkeeping of the exact law, not normalization of each gauge fiber by its physical pointwise Pfaffian. For the radius-2 exterior decomposition norm and fixed original η radii, the bound of exact_reference_transport (8) remains valid with Q_s/sqrt(3) replaced by M_s: a linear row costs at most 2/√3+1/√2<2 under the same Pfaffian-Gram estimate. Therefore for every depth,

    ∫dπ_(s+1)(h') ||ρ_(s+1)(h',·;η)||_(2,radii)
       ≤ ∫dπ_s(h) ||ρ_s(h,·;η)||_(2,radii).                         (4)

Indeed condition on h, use (3) and the exterior norm bound, then integrate the positive normalized next gauge kernel; it need not factor over blocks. The corresponding exact joint integral of each source coefficient is equal on the two sides before taking absolute values. Thus the positive signed vacuum partition (where its original AP transfer is admitted) and every normalized original ratio are unchanged at every depth. An independent scalar convention for the complete wave rescaling affects numerator and denominator by the same known factor, as in the donor, and may not be used to improve a normalized ratio.

**Optional wave convention.** If the actual next fermion variable is u_s times the raw output after a scalar wave conversion, use A_(s+1)=u_s²(I+Q_s A_s Q_s^T)/3 and include u_s in M_s. For 7/8≤u_s²≤9/8, the invariant interval is [7/24,3/5]; the cross-contraction satisfies M_s M_s^T≤3I/8 because it equals I−u_s² A_(s+1)^(-1)/3 and Q_s A_s Q_s^T≤3I/5. The same radius 2 remains nonexpansive: 2√(3/8)+1/√2<2. This is a conditional exact coordinate conversion, not a bound on the physical selected wave trajectory.

## 3. What goes wrong if the history covariance is replaced by a fixed contact

Without histories, representing the resulting law against a fixed A=I/2 Gaussian instead requires the *whole* fiber factor

    L_A(χ)=det(2A)^(1/2) exp[-χ^T C(A^-1−2I)χ/2].                 (5)

It integrates to 1, but its coefficient norm need not be 1. Diagonalize A with real orthogonal transformations; for each eigenvalue λ counted once per canonical pair (two pairs for each spin-four site/color eigenvalue), the ordered pair factor has radius-h norm 2λ[1+h²|1/λ−2|]. The product gives the exact norm, not just an upper bound. For the lower bound in exterior decomposition norm, in every even degree use the linear functional summing paired coordinate monomials with their matching signs. Its value on a decomposable wedge with row matrix F is Pf(F J F^T), for a signed canonical two-form matrix J of norm 1, hence at most sqrt(det FF*) in modulus by unitary compression. This gives the matching lower bound degree by degree.

Without the optional wave conversion put Δ_s=I/2−A_s. At h=2 the factor for a canonical pair is 1+14δ, δ=1/2−λ≥0. In particular

    Δ_(s+1) = (I−Q_sQ_s^T)/6 + Q_sΔ_sQ_s^T/3,
    log ||L_A||_2 ≤ 7 Tr Δ_s.                                     (6)

For site-diagonal Δ_s, Tr(Q_sΔ_sQ_s^T)≤Tr(Δ_s)/81 since each of the 3⁴ entries has an operator norm at most 1/9. Individual new deficits are local curvature/path discrepancies: for a single endpoint with average T̄=Σ_i w_i O_i, O_i orthogonal, I−T̄T̄^T=½Σ_ij w_iw_j(O_i−O_j)(O_i−O_j)^T. The exact one-cell check below gives a concrete nonflat loss. In a centered 3⁴ cell with all links identity except the spatial link (e_1,2) of fundamental holonomy diag(i,−i), the actual shortest-axis average gives Q Q^T=diag(689/729,689/729,1) in color, tensored with the spin identity. The starting A_0=I/2 therefore gives color deficits 20/2187, 20/2187, 0. An entire such cell contributes (2467/2187)^4 to (5)'s radius-2 norm. Independent copies in disjoint cell interiors multiply the factor, despite the exact fiber integral 1. One may choose the repeated pattern spatially inside each cell, away from any temporal seam. The calculation is an original allowed compact background used to test a **reference Gaussian coefficient norm**, not the signed interacting pressure or a global singular-value floor.

## 4. Remaining physical supplier

The exact quotient using the conserved signed Z makes (4) a normalized history-norm nonincrease, but its bound starts on the fine volume. A bound e^(A V_fine) is not e^(A V_s) at the coarse stop. A scalar pressure subtraction, performed identically in numerator and denominator, cannot by itself shrink this normalized norm. Eliminating history labels reintroduces (5) unless their contribution is controlled in an appropriate adapted norm. To use the donor's physical-support estimate, prove a fresh coefficient budget in each smaller current box for the actual generated normalized density, transport the supported test and its contacts, and prove original reflection/Healing on that same history. Neither an analytic zero-exclusion lower bound at fixed Ward mass (PR #287), nor a fixed-cutoff cofactor bound, supplies these every-stop requirements.

There is also a distinct pure-tag test explaining why the donor does not sum all microscopic external marks at one fixed radius inside Stated(X_s). In the flat normalized Gaussian reference, insert two independent left odd tags at one canonical Majorana pair per fine site. The exact integrated source polynomial is the product of (1±η_(x,1)η_(x,2)/2) over fine sites and stays unchanged at every stop by the normalized kernel. Its coefficient norm at fixed tag radius r>0 is (1+r²/2)^V_fine, while its vacuum coefficient is 1. No complete norm containing this unrestricted source list can then be bounded by e^(A V_s) at fixed V_s uniformly in depth. Use supported physical tests and their compatible radii, or track explicit pure-tag factors and expand them only with the specified physical word. This is not removal of source degrees or a negative statement for fixed-degree normalized Wilson observables.

**Validation.** Ran the exact integer JavaScript centered-cell replay below, using the complete 81 endpoints and 24 coordinate orders. This validates the noncoisometry and likelihood-cost countercheck. The oriented covariance and all-depth identities are analytic. No Lean build or interacting Haar integral was run. C14/C17/C18 acceptance, actual physical trajectory and accepted score are unchanged.

~~~js
// Exact centered 3^4 shortest-axis path average with one special fine link.
const perm=a=>a.length===0?[[]]:a.flatMap((v,j)=>perm(a.filter((_,k)=>k!==j)).map(p=>[v,...p]));
const P=perm([0,1,2,3]);
const step=[-1,0,1];let r_num=0n, r_den=81n*24n**2n, cells=0, special=null;
for(const a of step)for(const b of step)for(const c of step)for(const d of step){
 const y=[a,b,c,d]; let h=0;
 for(const pi of P) {
  const x=[0,0,0,0];let flips=0;
  for(const mu of pi){
   if(mu===1&&x[0]===1&&x[1]===0&&x[2]===0&&x[3]===0&&y[mu]===1)flips++;
   x[mu]=y[mu];
  }
  h+=(-1)**flips;
 }
 if(y.join()==="1,1,0,0")special=h;
 r_num+=BigInt(h*h); cells++;
}
if(cells!==81||special!==0||81n*(r_den-r_num)<r_den)throw Error("actual averaged cell");
const gcd=(a,b)=>b?gcd(b,a%b):a;
function frac(a,b){const d=gcd(a,b);return (a/d)+"/"+(b/d)}
if (frac(r_num,r_den)!=="689/729" || frac(r_den-r_num,6n*r_den)!=="20/2187" || frac(6n*r_den+14n*(r_den-r_num),6n*r_den)!=="2467/2187") throw Error("likelihood control");
console.log({qqt12:frac(r_num,r_den), initial_deficit12:frac(r_den-r_num,6n*r_den),
 likelihood_per_pair:frac(6n*r_den+14n*(r_den-r_num),6n*r_den)});

~~~

Independent integration check: the covariance interval and reverse Gaussian are retained at every history; the coordinate conversion is not used as a physical scalar estimate. The exact centered-cell arithmetic was replayed separately. The donor's horizon-specific bound must refer to the smaller current box after actual generated integration. No ledger change.
