# Exact hard-two weak-chart scalar normalization for the physical convolution collar

Target main `efa38049a1b4191cabece8660b2b4a24063448e4`; literal #1639 input `886cfeabfa1d5407e5c06ebb1895c4e19ae4b608`. This uses precisely the original-style convolution cutoff of `native_referee_source_packet148_20261231/target-hard-two-compound-rescaled-convolution-cutoff-same-law-dec31.md`, not the different plateau cutoff in packet140 or another agent's plateau factory. Its output is the actual scalar of the doubled fine gauge hard-two fiber. It is not a probability comparison of the subsequent mixed fermionic history, a signed source bound, an original-to-target RG theorem, or a score change.

## 1. Literal collar, shift and scalar factors

Write n=N^4 for coarse site count; there are 96 n positively oriented fine plaquettes, 45 n actual free relative links, and 135 n real relative coordinates, after the fixed parity-tree gauge and designated two-link hard constraint. Let r(P)^2=2−Tr P, S(A,V)=sum_f r(P_f)^2/2. Use the exact positive-type convolution c=f*f of packet148 (fixed scale δ=1/2000 there). Its normalized ratio c(P)/c1, c1=c(1)>0, is nonnegative and ≤1. Near P=1 it is strictly positive and smooth in r². With κ=−(log(c/c1))'(0) and q(t)=log(c(t)/c1)+κt near the identity, q(0)=q'(0)=0 and q(t)=O(t²). Physical coupling β and the shifted coordinate z obey z=β+2κ. The exact microscopic factor, including where c=0, is

    e^(β Tr P/2)c(P)=e^β c1 e^(−z r²/2) [c(P)/c1 · e^(κ r²)].          (1)

No logarithm at c=0. The shift can also be computed directly from the same convolution, without a numerical derivative. For a unit imaginary quaternion e, Haar invariance gives c(exp θe)′′|_{θ=0}=−‖L_e f‖²_{L²(Haar)} by two differentiations and skew-adjointness of the left vector field. Centrality makes the three unit-direction norms equal, and r²=θ²+O(θ⁴). Hence κ=‖∇f‖²/(6‖f‖²), exactly. The normalized radial Haar density is (2/π)sin²θ dθ; with fixed δ=1/2000, u=r/δ, define

    A=∫₀¹ exp[−2/(1−u²)] u² (1−δ²u²/4)^{1/2} du,
    B=∫₀¹ exp[−2/(1−u²)] u⁴ (1−δ²u²/4)^{3/2}/(1−u²)^4 du.
    c1=(2/π)δ³ A,     κ=(2/(3δ²)) B/A.

This uses the original f exactly. The independent angular versus chord-coordinate numerical consistency check agrees at relative 10^−65 (not a certified interval, and unused in the analytic proof); c1 is about 6.08577515107×10^−13 and κ about 8201156.57449 for this fixed δ. The large shift is a fixed cutoff constant, not a fitted change of physical bare law.

In the protected coarse weak chamber choose its curvature threshold small enough that the actual Wilson stationary A_*(V), which exists by the previously accepted hard-two Newton source, has every stationary plaquette strictly inside a fixed smaller positivity neighborhood of c. This requires c>0 there, not a plateau. All A_* and actual admitted relative log charts satisfy the same Wilson Hessian hull gap; its proof was from small relative coordinates and r(P)≤.001, not the value of c. Let H_*=S_AA(A_*,V) and ξ=A−A_*, with the actual Taylor decomposition S=S_*+ξᵀH_*ξ/2+Σ_f R_f(ξ) (the full linear sum is zero). Use principal complex Gaussian branch Re z>0. Put r_*f=r(P_f(A_*)), q_*f=q(r_*f²).

The exact scalar relative to this Gaussian is

    ρ_{β,N}(V) = exp(96n β)c1^(96n) exp(−zS_*)
                 (2π/z)^(135n/2) det(H_*)^(−1/2)
                 ∏_{45n e} J(A_{*,e}) · exp(Σ_{96n f} q_*f) · Z_rel(z,V).   (2)

J is normalized SU2 Haar density in literal principal relative logs, J(0)=1/(2π²); tree factors integrate 1. Every factor in (2) arises directly from (1), the actual stationary quadratic, normalized Gaussian and the ratio to the actual stationary Haar/collar values. The true relative integrand in Z_rel at each plaquette is

    exp(−zR_f(ξ)) Q_f(ξ),
    Q_f(ξ)= [c(P_f(A_*+ξ))/c(P_f(A_*))] exp[κ(r(P_f(A_*+ξ))²−r_*f²)].     (3)

This is the exact whole factor on affected/bad regions, also at c=0. On a good plaquette (every incident ξ≤η), for fixed tiny positivity margin and sufficiently large y, Q_f=exp(q(r²)−q_*f) and the good factor is

    a_f=1_good [exp(−zR_f+q(r²)−q_*f)−1].                              (4)

Use the same η=y^−1/2 exp[(loglog y)^2] as packet140, Re z∈[y/2,2y], |z|≤3y. The relative log difference q(r²)−q_*f is O(η), uniform in actual weak V, since q is fixed smooth and the plaquette depends on a fixed number of relative links. At a flat retained V, A_*=0, all P_*=1, and this improves to O(η^4). Cubic R_f gives |a_f|≤C(yη³+η), with η^4 available for the flat collar contribution. Good Haar factor is unchanged, O(η). A touched bad factor (3) has |Q_f|≤C, uniformly on the actual guarded admitted chart, since c(P_*) has a fixed positive lower bound. This bound includes zeros and uses no inverse of c(P). Fixed local incidence absorbs the C factor per affected plaquette into C^{number of affected free variables}. No artificial hard noise, no Pfaffian density or soft transfer enters this fixed-V scalar.

## 2. Exact same-collar elementary gas and the physical bad-cluster reserve

Use packet140 `target-hard-two-actual-weak-complex-Gaussian-zero-free-connected-cluster-dec30.md`, §I: true bad set B={|ξ_e|>η}, connected components with actual buffers and actual touched plaquettes, signed auxiliary exclusions −1_bad outside mandatory buffers. In the true component T_C replace its touched factor by (3). For every other plaquette replace the good elementary factor by (4). Then the exact pointwise finite expansion still holds: the actual B indicators and mandatory good buffer determine the true branch; each touched plaquette and Haar factor occurs once in T_C, good factors vanish on touched plaquettes, and outside the true component good factors recover the same exact ratio (3). No double counting of c1 or q_*; if any affected c(P)=0 the original activity is zero. On the all-good branch every factor uses the fixed smooth positive collar neighborhood, so (4) is legitimate there.

For a selected union of true bad components, use the exact harmonic extension of packet140 `target-hard-two-actual-weak-complex-Gaussian-harmonic-extension-cluster-stability-dec30.md`: the principal positive H_EE has exponentially bounded inverse and its boundary data are good by the actual mandatory buffers. The extension therefore leaves each selected touched plaquette unchanged and keeps all other plaquettes in the fixed positivity neighborhood, with the true compact relative log guards. This full extension is an admitted field for the *convolution* collar, even though c is not constant there. The Wilson hull positivity and cubic estimates are geometric and give exactly the old lower

    1/2 ξ_Iᵀ (C_II)^−1 ξ_I + Σ_{f touches B} R_f(ξ_I) ≥ c_* ||ξ_I||².   (5)

Admission, not equality c=1, was used in the extension: c's value affects the multiplicative factors (3), not the Wilson Hessian. The selected marginal is the same genuine Gaussian Schur form C=H_*^−1. The bounded Q_f and Haar ratios in true components pay at most C^{|I|}; since touched roster has bounded incidence, they cannot consume the yη² per true bad edge supplied by (5). The old complete-square argument for extra auxiliary seeds and the fixed distant/near assignment likewise depends only on H, true mandatory good buffers and ξ≥η. The new Q factors add no variable support. Hence the identical mixed activity estimate holds with

    w(P)=(C max(yη³+η, e^(−c yη²)))^{m(P)},

where P denotes actual merged elementary polymer with m(P) labels in the same old roster. On the flat chamber the collar part of the good bound is η^4; using η is harmless. The same real covariance interpolation stability follows from finite-range gap and small cross-block row sums, with spare norm reserve. This proves the required replacement of the earlier plateau-specific factorization and stability, without applying the plateau Witten theorem to the convolution law.

## 3. Actual same-cutoff complex zero-free scalar

Every subsequent step of packet140 §§II–IV uses only the elementary support roster/count, the mixed absolute Gaussian stability bound with reserve, and the small good weights. These have just been verified for the convolution law. The Gaussian density derivatives (not derivatives of sharp predicates) give the same Cauchy endpoint factorial sqrt(α_u!), y^r paid by z^−r. Rooted child summation still uses unchanged bounded-incidence labels and row-summable C kernels; the finite changed constant in w(P) is absorbed by the original delayed y. The decorated compatible-tree gas and Mayer tree bound are exact algebraic identities, so their rooted small support estimates and analytic scalar logarithm follow with the same proof. In particular Z_rel is nonzero in the sector interior, and its actual connected logarithm is an absolutely convergent sum with a positive exponential cover reserve. This is a genuine new compatible cutoff-specific scalar proof, not an appeal to a separate plateau-law result or a global complex normalized vacuum ratio. Fixed coarse link derivatives, rough chamber and soft mixed-grid coefficient transport are not asserted.

## 4. Common flat scalar pressure, uniform toron and period normalization

Consider first V=I, or any flat retained V (arbitrary flat coarse holonomy). Then A_*=0 in the literal relative tree frame, S_*=0, q_*f=0, and the hidden Hessian H_V is a finite-range gapped operator on 45 free link types per coarse site, each with three colors. On every contractible box the actual relative root gauge for flat V removes all retained links; its diagonal adjoint transformations are orthogonal and preserve Haar, cutoff, good/bad predicates and elementary amplitudes. In those local frames H_V is exactly the flat finite stencil H_∞. This is not a claim about a global gauge transform of the toron or the physical fermion overlap.

Let ρ_N^flat(z)=ρ_{z−2κ,N}(V), with the branch of the logarithm fixed by (2) and the connected log above. The Gaussian trace normalization has an exact period-independent pressure: take a fixed κ_H>0 so T=1−κ_H H has ||T||≤r<1 uniformly all finite periods and on the infinite flat stencil. The actual anchored trace log is

    n^−1 log det H_V = −135 log κ_H − n^−1 Σ_{m≥1} Tr(T_V^m)/m.

At any anchored site, a walk with fewer than cN finite-range steps is contractible and its local trace is exactly that of the infinite stencil. The remaining per-site trace is bounded by 135 r^m, since the finite operator and the infinite convolution have norm≤r. Consequently n^−1 log det H_V differs from the common infinite flat pressure by O(e^−cN), uniformly all flat torons. The infinite stencil gap follows by periodization of compactly supported vectors (or dense Fourier grids); no gluino spectral gap is involved.

The same local comparison holds for H_V^−1 on any cluster cover of total size <c'N chosen small enough that its lift and an additional fixed-fraction N halo are contractible. By the Neumann series, every path leaving that halo or winding has length≥c''N. After the local orthogonal frame identification, on every pair of selected coordinates the covariance difference from the infinite flat C_∞ is bounded by C exp(−cN) exp(−h distance), taking a smaller h (the cluster diameter is at most c'N). This yields an exponentially small row-sum difference, not a microscopic-volume determinant ratio. The infinite selected marginal stability follows by taking larger flat tori for each finite pattern in the finite-volume estimate with the Gaussian norm reserve, then dominated convergence. No infinite physical gauge measure is needed; only the flat Gaussian stencil and finite elementary factors.

For clarity, the connected pressure comparison is not obtained merely by periodizing the Hessian. Use the exact decorated tree/Mayer representation of §3. Every log term has a connected cover obtained from the base supports, physical short paths on decorated tree edges, and bounded-length paths joining incompatible constituent supports along one spanning tree of its connected incompatibility graph. The latter spanning tree may be fixed by the occurrence labels; this is translation covariant. Its cover size is paid by the spare exponential on the sum of constituent support sizes, since the extra connector length is at most C times number of links. A cluster's coefficient is distributed over the distinct physical cells of its actual constituent supports with weight 1/(number of those cells). This yields the exact log per-cell pressure as a sum rooted at a fixed cell at V=I. On a flat toron, the local frame comparison gives the same estimates for the average of all rooted sums. The anchored root hit estimate also bounds terms with connector paths, by cutting at an edge and the exponentially summable two endpoint bound; or for our scalar rooting simply use that the root lies on a constituent support. Large-cover connected terms (total cover ≥c'N) contribute O(e^−cN) per cell by spare exponent. This statement uses total weighted cover size with multiplicity where the same decorated polymer is repeated in a Mayer term; the rooted expansion has this spare directly.

For small-cover terms the local geometric pattern and Mayer incompatibility coefficient are literally the same on the lifted infinite chart. A local orthogonal adjoint frame change can mix individual color-coordinate endpoint labels, so the comparison is made after the exact sum of color endpoints on each fixed physical link endpoint/forest tree (covariance heat contractions are invariant under such orthogonal changes). Physical link locations, paths, support labels and cover weights are unchanged; the endpoint-resolved absolute majorants can then be applied in the common frame. The only difference after local framing is the Gaussian covariance. Telescope the explicit decorated forest edge kernels: a changed edge is bounded by C e^−cN e^−h distance, so one marked edge costs e^−cN times the same summable kernel majorant. The number of choices is paid by a polynomial in total support size. For the Gaussian forest density, interpolate between C_V(x) and C_∞(x) with the same fixed forest parameters x. The above row-sum estimate is O(e^−cN), hence positive lower and norm reserve persist under interpolation (small covariance perturbation gives small precision perturbation). One derivative in this interpolation is the exact Gaussian heat identity

    ∂_s density = (1/(2z)) Σ_{a,b} (∂_s C_s(x))_{ab} ∂_a∂_b density.

It adds just two coordinate derivatives to the original forest endpoint multi-index. The same Cauchy argument with spare Gaussian norm gives the extra factor y, canceled by |z|^−1. The increase of endpoint factorial weights is bounded by 2r+2 if there were r forest edges (including a=b); and Σ_{a,b}|∂_s C_{ab}|≤C·|I|·e^−cN by the row bound. Thus one interpolated density difference is bounded by the original absolute decorated tree majorant times a polynomial in support/edge count and e^−cN, using possibly larger harmless universal constants and smaller spare support exponent. Sum the changed factors over the Mayer product, again paying polynomial choice count by the spare. This supplies the coefficient comparison that a bare one-loop pressure asymptotic would not give. For all patterns of size <c'N, lift uniqueness and equality of local constraints follow from the connected cover construction; no changed global contour or long-path alias. Therefore the infinite rooted log pressure p_rel(z), defined by these exact local activities with C_∞, is absolutely convergent and analytic, and

    | n^−1 log Z_rel(z,V) − p_rel(z) | ≤ C e^−cN                           (6)

uniformly for flat V, large y in the same complex sector. All local activity cutoffs and β/z choices are the same physical convolution collar; error constants do not use a massless vacuum. This proof gives a common *first hard scalar* pressure, not yet the terminal compensated ratio in the subsequent compound/soft history.

The sector parameter y fixes η and all support predicates during each complex proof. For real z in the sector, the physical relative scalar is positive and all cluster coefficients are real, so the connected logarithm selected by the activity marker agrees with the real logarithm. On overlapping sectors the finite-volume exact logs agree by analytic continuation from the real interval, and their locally uniform pressure limits agree as well. Thus the choice of sector proves estimates rather than defining a different pressure.

Combining (2), Gaussian pressure and (6), the actual common flat pressure is

    p(z)=96(z−2κ+log c1)+(135/2)log(2π/z)+45 log J(0)
         −(1/2) p_det + p_rel(z),

where p_det is the exact infinite trace density above. Thus

    | log ρ_{z−2κ,N}(V) − N^4 p(z) | ≤ C N^4 e^−cN,                  (7)

with the exact branch and all actual scalar constants restored, uniformly any flat retained toron. The finite scalar normalization may therefore be replaced by this common pressure with only the stated exponentially small finite-period compensation in this flat chart. The massless gluino overlap at the retained V is still a spectator, and may have zero determinant even here; (7) says nothing about its normalized probability, accidental zeros, marked rough-chain tails, or final physical scalar lower on a nonflat mixed history. Arbitrary rough V and actual marked return remain open. No T14, T15 or score claim.
