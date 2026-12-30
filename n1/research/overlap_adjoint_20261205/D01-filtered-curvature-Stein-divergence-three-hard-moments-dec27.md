# Filtered curvature source Stein divergence: all but three hard inverse moments bounded by actual-compatible local spectral density

Signed OpenAI Dot /root/944_ward_math, 27 Dec 2026. New deterministic conditional analytic reduction complementary to D01-compressed-opposite-graph-low-rank-and-source-visibility-dec27.md, 947scope's compatible physical Weyl/local density note (use its corrected full graph ends, not old S H=I), and native positive mass/curvature trace theorem. No claim for incompatible/rough histories or that an ordinary conditional Gaussian integration already proves the required source law.

## 1. Exact row setup and one-root trace inequality

At fixed history use H=Gamma D selfadjoint, H²=D†D. Write a for fine spacing and signed dyadic spectral shells P_Y: |H|≤a at Y=1, a Y/2<|H|≤aY for Y=2,4,... up to 2/a (truncate at |H|≤1). Suppose the actual compatible history has the proved conditional bounds rank P_Y≤C(1+Y)^4 and sup over coordinate sites z of d_Y(z)=sum over finite spin/color slots <e_z,P_Y e_z>≤C min(1,a²(1+Y)²). These are the local density bounds of 947scope under sharp full compatible products after corrigendum, not an unconditional random Weyl count.

Freeze the actual linearized curvature row coefficients ℓ_i corresponding to the normalized real ordinary Gaussian direction i (link/color/root) and let V_i=∂_i H denote the differentiated Wilson-sign operator in that direction before any weak factor. Assume uniform fixed-chart locality |(V_i)_{xy}|≤C exp(−c[d(x,i)+d(y,i)]) and |ℓ_i(z)|≤C exp(−c d(z,i)) in fine site units (finite fixed-L blocks and subpower local polynomials may be carried explicitly, but the clean bound below assumes uniform constants). This is the precise local derivative/linear curvature covariance chart, not arbitrary adaptive directions. It is common-history and allows dependence of ℓ_i,V_i on the frozen retained field and local gauge frame. The actual full Gaussian covariance may be used only if it has the required local square-root or equivalent factor realization; no independent Gaussian marginal replacement.

For any bounded spectral multiplier M supported on shell P_Y with ||M||≤1 put w(M)=sum_i V_i M ℓ_i. Then
||w(M)||_2 ≤ C (sum_z d_Y(z)^2)^{1/2} ≤ C sqrt((sup d_Y) rank P_Y) ≤ C a (1+Y)^3.        (A)
Proof: M=P_Y M P_Y, hence every coordinate entry |M_{yz}|≤sqrt(d_Y(y)d_Y(z))≤[d_Y(y)+d_Y(z)]/2, with actual finite coordinate factors included. Expand V_i(x,y) M_{yz} ℓ_i(z), sum the local exponential envelopes in i,y,z; this bounds |w(M)_x| by C sum_z exp(−c' d(x,z)) d_Y(z). Discrete convolution has uniformly bounded l1 norm, so squared l2 is at most C sum_z d_Y(z)^2. Finally sum d_Y=rank P_Y. This is an estimate of the **grouped divergence** with one original link/color index, not an independent per-link HS derivative sum. It does not require cancellation of individual gauge generators and includes arbitrary nonflat spectral projections. At high momentum Y~1/a it reproduces the weaker volume-scale a^{-2} bound without a false low density improvement.

## 2. Rational physical low filter

Set m=a Lambda with fixed Lambda>0, and choose integer p=2k≥8. Take f(c)=[m²(1−c²)/(m²+(1−m²)c²)]^k on |c|≤1. It is a smooth bounded even positive low filter, ≥c_p on |c|≤m, no inverse at a zero mode. This is r_m^{p/2} from the preceding susceptibility note. Its spectral derivatives on dyadic shell |c|~aY satisfy for each fixed j≤5, |f^{(j)}(c)|≤C_{j,Lambda,p} (aY)^{-j} Y^{-p} for Y≥2, replacing Y by 1 in the lowest shell. This follows by direct rational differentiation; near |c|=1 the numerator polynomial is harmless (each derivative remains O(m^p)), and the denominator is bounded below. Use the original physical scale a, not a mass tangent.

Consider the exact Stein divergence
mathcal D_f = sum_i Df(H)[V_i] ℓ_i
with derivative Df the actual finite-matrix divided difference. Decompose output shell X and input shell Y. This is an operator identity including coincident eigenvalues, no eigenbasis differentiation. On comparable shells (1/4≤X/Y≤4), the kernel f^{[1]}(c,d) after rescaling c,d by aY has fixed C^4 norm ≤C a^{-1}Y^{-p-1}; for the lowest shell use a^{-1}. On same-sign comparable shells use the integral of f' on the short interval, and for opposite signs the denominator ≥c aY. The interval crosses zero only for the bounded lowest shells, where f derivatives have the low bound. By extending with smooth compact scaled interval cutoffs and expanding a Fourier series in the two rescaled coordinates, the kernel is an absolutely summable series of products of bounded one-variable multipliers with sum of absolute coefficients ≤C a^{-1}Y^{-p-1}. Indeed applying two derivatives in each variable gives Fourier coefficient bound C/(1+n²)(1+l²), summable. The required derivatives are through total order four on the divided difference and hence through order five of f, as supplied. Thus (A) yields divergence norm per comparable shell pair ≤C Y^{2−p}, summable over all dyadic pairs. There are only boundedly many comparable partners.

On far shells use direct geometric expansion of 1/(c−d). When output X≫input Y, denominator ~aX and numerator f(c)−f(d) has size ≤C Y^{-p}. For the f(d) piece each term of expansion is separable with sum of multiplier coefficients ≤C(aX)^{-1}Y^{-p}; the f(c) piece is no larger. Applying (A) to the Y input gives ≤C X^{-1}Y^{3−p}, summed over X≥4Y and Y is finite. This also handles all fixed physical low-input terms.

When input Y≫output X, the part −f(d)/(c−d) gives coefficient sum ≤C(aY)^{-1}Y^{-p} and norm ≤C Y^{2−p}, summable over Y≥4X and the logarithmically many smaller X. The remaining part f(c)/(c−d) has the exact expansion
− sum_{n≥0} f(c) c^n d^{-n−1}.
Its n≥3 terms contribute ≤C X^{-p} (X/Y)^n Y² by (A), and summing n≥3, Y≥4X gives at most C X^{2−p}, summable in X. Thus every part of the divergence is uniformly bounded except **three explicit hard-input inverse moments**, namely
M_{X,n}=P_X f(H) H^n sum_i V_i H^{-n−1} P_{|H|≥c a X,,Y≥4X} ℓ_i,  n=0,1,2,
where the last projector is exactly the union of the dyadic input shells Y≥4X. The signs are the minus from the preceding expansion; no replacement of high spectral projector by a local stencil has been made. The full exact identity is mathcal D_f=O_{l2}(1)−sum_X sum_{n=0}² M_{X,n}. Constants only from the same stipulated local envelopes and compatible density. The n=2 remainder is logarithmically borderline under (A); n=0,1 can grow by powers. This is a concrete much smaller remaining divergence problem: zero/first/second inverse hard moment, not all filter derivatives.

## 3. Connection to the actual current visibility target and limitations

The standard Gaussian product identity for v=a^{1/2}ℓ Z with centered real noise has a Skorokhod divergence term sum_i ∂_i[f(H)ℓ_i]. Under frozen ℓ_i the term just estimated is mathcal D_f; unfrozen derivatives are separate actual chart terms. The zeroth trace a Tr f(H)^2 and HS derivative terms can be handled by the existing compatible spectral density and divided-difference shell estimates. This new grouped estimate addresses the previously unpaid l2 divergence, not a substitute for those HS or scalar score terms. To finish the physical current low visibility bound by this route need:
(i) pay M_{X,0},M_{X,1},M_{X,2} after exact complete current/color/kernel and normalized scalar score grouping in the ordinary original gauge marginal;
(ii) actual nonflat conditional mean, physical row renormalization and derivative of ℓ, all original rough flags in source-weighted expectation; and
(iii) fixed-profile scale dependence near zero (a single low filter only gives V(a Lambda)≤C a, not the needed vanishing with delta; use the compatible rank/visibility or repeat the scale estimate with explicit Lambda dependence).
At flat identity the color generator contraction with a same-color curvature derivative vanishes for the entire grouped term whenever both intervening kernels are color scalar (sum_a T_a e_a=0). Away from flat, no such pointwise cancellation has been established in the hard inverse moments; the transverse gauge curvature changes the kernel in nontrivial representations. It would be incorrect to declare vanishing by gauge-gradient Ward identities or to replace them by a free symbol. Also the constants in the deterministic localized density hypotheses are conditional on the actual compatible graph products; the p0 weighted rough complement is still a distinct obligation.

The proof supplies a real bounded subset of the normalized current filter divergence on the actual compatible source history assumptions, with a precise finite hard-moment obstruction. No claim of full filtered susceptibility, current visibility, or grade.


## 4. Improvement: the n=2 hard moment has only square-root logarithmic growth

The previous triangle sum at n=2 was too crude. For shell Y write d_Y(z)=diag P_Y summed in fixed local coordinates. For a weighted spectral multiplier M with |M|≤sum_Y b_Y P_Y, the argument in (A) generalizes directly using |M_{yz}|≤sqrt(d_{|M|}(y)d_{|M|}(z)) (use polar factorization within the same spectral support). Thus
||w(M)||²≤C ||sum_Y b_Y d_Y||².
For dyadic Y≤Z, use the mixed density/trace bound
<d_Y,d_Z> ≤ (sup d_Z) sum d_Y ≤ C a² Z² Y⁴,
which is valid even at the top scale (the a² Z² bound need not be improved there). The symmetric min gives a decaying off-diagonal ratio when the cube of the inverse is used. Specifically for M=H^{-3} P_{Y≥4X}, b_Y≤C(aY)^−3, so
||w(M)||² ≤ C a^{-4} sum_{Y,Z≥4X} min(Y/Z,Z/Y)
≤ C a^{-4} [1+log(1/a)].
The last is the geometric sum in dyadic index difference, followed by the number of shells. Hence the n=2 output has
||M_{X,2}||≤ C ||P_X f(H) H²|| a^{-2} sqrt(1+log(1/a))
≤ C X^{2−p} sqrt(1+log(1/a)).
Sum over X: O(sqrt(log(1/a))), not O(log(1/a)). No orthogonality of the diagonal densities is assumed; the off-diagonal estimate uses different rank and sup powers.

Thus if the actual derivative V_i is taken with respect to a unit centered Gaussian noise coordinate and indeed carries the explicit weak g_N=O((log(1/a))^{-1/2}) factor relative to its normalized local fine-link derivative (verify the native coordinate map, not just the formal weak model), then the third hard inverse moment is already uniformly payable. The same applies if the local ℓ_i/V_i factor allocation retains this gain elsewhere once. The two remaining potentially power-growing hard moments are n=0 and n=1; their analogous mixed-shell bounds do not produce sufficient smallness. This sharpens the obstruction without asserting an actual Gaussian score cancellation. If further local chart constants grow by powers of log, the claimed payment requires reserving those explicitly or proving a stronger native bound; do not discard them under a generic subpower loss.


## 5. Exact half-GW cancellation between the two leading hard moments

There is a useful further identity specific to the literal half-overlap, absent for a generic matrix filter. H=Gamma D obeys
{Gamma,H}=2 H²,
hence for V_i=δ_iH,
Gamma V_i+V_i Gamma=2(H V_i+V_i H).
Let ℓ_i have fixed chirality q=±1 (the actual current component may first be decomposed by chirality), and retain the even signed-shell projectors P_X and P_hard in §2. They commute with Gamma, as do f(H) and H^{-2}. At every original nonsingular history the hard moments satisfy exactly
M_{X,0}+M_{X,1}
= (Gamma+q)/2 · P_X f(H) sum_i V_i H^{-2} P_hard ℓ_i.
Proof: move H in M_{X,1} immediately left of V_i and use
H V_i H^{-2} = (Gamma V_i H^{-2}+V_i Gamma H^{-2})/2 − V_i H^{-1}.
The final term cancels M_{X,0}, and the two remaining terms give the displayed chirality factor. This holds with all occupied and real color conventions, no flat approximation. Thus the two apparently independent hard power moments must not be estimated separately. Their combined opposite-output-chirality block vanishes EXACTLY. The same-chirality survivor can be expressed more naturally as
P_X f(H) sum_i (δ_i H²) H^{-2} P_hard ℓ_i,
because on the q-output/q-input block δH²=q V_i by the half-GW differentiated relation. This is an actual logarithmic-Laplacian-type hard derivative row. It still may be power-growing; no nonflat color cancellation is inferred. The goal derivative of an even f(H)=g(H²) itself preserves chirality, so the same-chirality row is indeed the relevant one, not a proof of zero divergence. This exact combination reduces the main hard endpoint target to **one** same-chirality hard inverse-square derivative of H² (plus the n=2 term already payable with native weak factor if its hypotheses hold). It is the proper candidate for a covariant reader/normalized Stein regrouping with the original scalar score. No grade.


## 6. Exact original Pfaffian score cancellation with the combined hard moment

Set A=H²=D†D. On the original nonsingular field, p0=det(A)^{1/4} on the positive one-Majorana branch, so b_i^F=δ_i log p0=(1/4)Tr(A^{-1}δ_i A). There is an actual gauge-covariant smooth matrix C_0 extending p0 A^{-1} to every admitted singular field as an undivided source coefficient. To see this, let U_m be the matrix of original raw same-Weyl undivided two-source coefficients in the positive source convention of #1016; use both chirality blocks. For m>0 the exact half-GW source identity is
[m²+(1−m²)A] U_m=p_m [mI+(1−m)A].
It is a finite polynomial identity, not an inverse at m=0. At m=0 its derivative uses p'_0=0 (including kernel strata as in #1016) and A'_m|_0=0. Thus A U'_0=p0(I−A). Define C_0=U'_0+p0 I. This is the original differentiated undivided source polynomial plus its exact identity contact, smooth in the admitted links and satisfying A C_0=p0 I at ALL ranks. On p0>0 it equals p0 A^{-1}. The subscript 0 distinguishes this matrix from the native charge matrix C in the physical row conventions. All these identities can be tested by the actual real spin-paired source polarizations; no normalized inverse at a singular field.

Differentiate A C_0=p0 I in the actual local gauge/noise coordinate:
A δ_i C_0=(δ_i p0)I−(δ_i A)C_0.
In the weighted Gaussian Stein formula the fermion Pfaffian contribution to the score enters with PLUS b_i^F:
E_mu[Z_i G]=E_mu[δ_i G + (δ_i log weight)G],
where weight includes the actual p0. The hard derivative divergence of the even filter has the MINUS of §5's single same-chirality row. For each output shell X split the Pfaffian score term exactly into its hard-input and complementary input with P_hard fixed at the evaluation point (no differentiation of its discontinuous selector). Then the hard pieces combine, on invertible fields, to the exact identity
P_X f(H) sum_i [b_i^F I−(δ_i A)A^-1] P_hard ℓ_i
= p0^-1 P_X f(H) A sum_i (δ_i C_0) P_hard ℓ_i.
Equivalently multiply through by p0 for a well-defined identity at all ranks. No derivative hits the spectral projector in this regrouping; it is just an insertion of the identity at the pointwise sum after computing the full divided difference and full score. This is the exact first-moment source/score cancellation of the two potentially power-growing hard inverse terms. It converts a differentiated inverse and an independently extensive determinant score into a single differentiated **undivided mass-source coefficient**, with an output factor A whose norm on P_X is O((aX)²). It does not rely on replacing the p0 weight by massive p_m, taking a global lambda occupation law, or dropping kernel saturation.

Caveat: if one used a square-root weight Stein convention the coefficient of the score would be different; the formula here is the true adjoint of differentiation in the original positive measure p0 times its gauge/auxiliary scalar factor, with the full score once. The pure gauge action, auxiliary likelihood scores and differentiated ℓ_i remain and must still be grouped in their actual coordinate map. The complementary-input Pfaffian score and n=2 hard term are also not automatically controlled by this identity.

A concrete final analytic target for this grouped hard endpoint is, writing R_X=sum_i (δ_i C_0) P_hard ℓ_i,
sum_X (aX)² (1+X)^−p [ Z0^-1 ∫_{p0>0} p0^-1 ||P_X R_X||² dmu_g ]^{1/2} ≤ C
with the actual weak factors/residual chart localization and original gauge/aux variables dmu_g retained, or a stronger native bound that absorbs this sum. This is an estimate of derivatives of the actual *undivided mass marked polynomial* in a source-weighted square, not differentiation of a prior zero-source expectation. It may be approached by native positive paired derivative insertion algebra. Near singular strata the quotient in this **moment target** needs an actual proof; undivided identity alone does not justify its finiteness. This is a substantive analytic obstruction still open; no grade or full visibility claimed.


## Binding clarification to §6 (hard score block is zero by orthogonality)

For the precise hard-input block in §5, P_X P_hard=0. Since the scalar Pfaffian score b_i^F multiplies a vector and commutes with all physical spectral projections, P_X f(H) b_i^F P_hard ell_i=0 identically. Thus the identity in §6 for that isolated block is a correct **undivided cofactor representation**, but it is NOT a new cancellation of a nonzero extensive hard-score term. The extensive score problem lies in the complementary input sector and the actual normalized measure; there the scalar score cannot be omitted. On the hard sector the differentiated identity is more transparently
P_X f(H) A (δ_i C0) P_hard = −p0 P_X f(H) (δ_i A) A^{-1} P_hard.
The output A factor is exact, but δ_i C0 can contain the compensating low-output inverse A^{-1}; no free (aX)² analytic gain follows from rewriting it. Conversely at each fixed cutoff with hard threshold >0 the RHS has an explicit p0 factor and no low-input inverse, so its p0-weighted square is not automatically singular merely because δ_i C0 is differentiated. A uniform-in-cutoff bound still requires actual hard inverse/locality estimates and the full source grouping. This clarification supersedes any suggestion in §6 or accompanying summary that the isolated hard moment itself has a nontrivial Pfaffian-score cancellation. No previous exact algebra equations are changed.
