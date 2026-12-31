# Continuation of actual four-phase estimate (#2392), §4 (#2393)

Root checked the trace/rank-halving derivation and old-span algebra independently; D01 independently narrow accepted §§1–6, additional U13 peer pending. No score or full gate.

## 5. Rank-free strong operator localization by normalized trace and iterative rank halving

The rank factor in §4's volume estimate can be eliminated entirely. Define the single actual nonnegative scalar
Q(U)=C [a(Tr A)^{1/4}+(1+log1/a)^{1/4}(Σ_μ||[U_μ,A]||HS²)^{1/2}].
The proof of §1 gives for EVERY actual y, with no norm restriction,
||C_I y||² ≤ (||n_y||_{4/3}/a) Q(U),
and E_m[F_I Q]≤P_Nρ. All subsequent subspace/halving choices use this same pointwise scalar. There is no separate source/probability for any adaptive subspace.

Let R be as in §4, arbitrary rank r, or any actual subspace such that each unit w∈R has preimage C_Iv=w with ||v||≤α^-1. Any subspace R'⊂R inherits this property. For r'=rank R'>0, define normalized density n_{R'}(x)/r', its sum is 1. Adaptive H'={x:n_{R'}(x)/r'>a⁴ B0²} gives |H'|≤a^-4 B0^-2 independently of rank. Average over the mathematical uniform unit sphere w∈R' at each fixed actual field (NOT a new physical integration). Put y=(1−P_H')w. For x outside H', E_w n_y(x)=n_{R'}(x)/r'. Standard second sphere moment for a positive matrix L on R' gives
E_w (w† L w)² = [(Tr L)²+Tr L²]/[r'(r'+1)]≤2(Tr L/r')²
(complex sphere; real sphere analogous constant3). Apply to L=R'P_xR' and Hölder, so E_w n_y(x)^{4/3}≤2^{2/3}(n_{R'}(x)/r')^{4/3}; inside H' y=0. Then
E_w ||n_y||_{4/3}≤(Σ_x E_w n_y(x)^{4/3})^{3/4}≤C a B0^{1/2}
using normalized density sum1 and cap outside H'. Bounded preimage gives ||y||^4≤α^-2 ||C_I y||² for all w. Jensen and Q bound yield
[Tr(R' (1−P_H'))/r']² = (E_w ||y||²)² ≤ E_w||y||^4 ≤ C α^-2 B0^{1/2} Q(U).
This normalized trace bound is already rank-free, but it additionally implies a simultaneous whole-subspace operator bound, as follows.

Fix desired ε>0. On the SINGLE actual good condition
C α^-2 B0^{1/2} Q(U) ≤ ε^4/4
the normalized trace leakage of every such R' is ≤ε²/2. At first R'=R choose H' above and consider the positive compression R'(1−P_H')R' on R'. Its trace ≤r'ε²/2. Split R' orthogonally into G' (spectral ≤ε²) and remainder R'' (spectral >ε²). Then ||(1−P_H')G'||op≤ε (because squared norm compression as stated), and rank R''≤r'/2. Repeat with R'' and its own normalized-density H''. Every new step satisfies the very same deterministic Q condition and inherited bounded preimage, not a fresh estimate. After J≤1+log₂ d_fine=O(1+log1/a) steps no remainder. Let H be union of all adaptive H' and G_j the orthogonal discharged subspaces; rank sum =rank R. Then
|H|/V_fine ≤ C J B0^-2,
||(1−P_H)R||op ≤ ε sqrt(J),
since w=Σ w_j orthogonal, each ||(1−P_H)w_j||≤ε||w_j||, and Cauchy over J. Empty R trivial. All spectral threshold selections are finite-dimensional Borel (ties assigned ≥ or < consistently), no external adaptive profile.

Failure of the single Q condition has original weighted mass
E_m[F_I 1_bad] ≤ P_N α^-2 B0^{1/2} ε^-4 ρ.
Choose α=ρ^γ, B0=ρ^-δ, ε=ρ^ζ with positive constants satisfying 2γ+δ/2+4ζ<p. Original raw near-mass cap P_N F_I/ρ times weight ρ^p pays this entire failure. On the complement H has residual-small spatial volume fraction O(Jρ^{2δ}) and strong simultaneous op leakage O(√Jρ^ζ), REGARDLESS of rank of R, native low subspace, or constrained high-singular subspace. No count/union over adaptive histories or support choices. J is polynomial in RG depth and residual-subpower.

In particular use P=E_U actual native c≤Cm and R left singular output of X=C_I P above α. Then ||(1−P_H) C_I P||≤ε√J+α, and as §4, (1−P_H)P differs in op norm by O(ε√J+α) from an actual rank≤2k map. Alternatively use R own high-singular space |C_I|≥α to control entire constrained response outside H, not only native low: ||(1−P_H) C_I||≤ε√J+α. This is a genuine uniform necessary geometric structure from existing actual Fourier/local source, even for arbitrarily large rank.

It still does NOT imply an actual microscopic localized box, or that P_H reduces native E_c. The adaptive H is small only in residual physical fraction; independent height hybridization between this concentration and the fixed old outside rank remains. No generic balanced-saturation completion.

## 6. Exact external row reduction to fixed old span, with paid error classes

There is also a simpler algebraic consequence that does not require adaptive H or rank-halving. On true native near-mass U, C0=mK_mΓ restricts to an invertible Hermitian on P_U, uniform inverse norm C(C_*), and commutes native E_c because Γ preserves their heights. Write R0=(C0|_U)^-1 P_U. For actual fixed smooth external row f,
fE_c = e_f E_c + h_f E_c,
e_f=f C_I R0, h_f=f(C0−C_I)R0=f K_m T† A_old^-1 T P_U.
This is exact per independent native height c∈U, using C0R0=P_U and cancellation of mK_mΓ in the actual rank update. The SAME coefficient row b_f=f K_m T†A_old^-1 multiplies every old T E_c; there is no height-dependent least square fit. Both e_f,h_f have deterministic norm ≤C||f||≤P_N sqrt(a), even if b_f itself large. The formula holds on supported full old rank, and deficient F_I branches have actual zero weight. Right endpoint analogous by adjoint/physical charge pairing.

As §1 applied to raw literal f/sqrt(a) (smooth site bound and norm), E_m[F_I ||e_f||²]≤P_N aρ. This does not assume diffuse fE_c, because the raw f is used BEFORE C_I and the true bounded R0. For actual near-mass independent cells with K_I=K_m−Δ, native diagonal plus rank SVD gives pointwise unweighted absolute sum ≤C_I m^-1 ||r||||s|| for any two rows r,s before their respective independent native masks, including path-adaptive r,s. Hence actual both-error contribution
E_m[F_I Σ_{c,d∈U} weight |e_f E_c K_I E_d e_g†|]≤P_N ρ^p
by same-law weighted Cauchy, and one-error/one-old-span contribution ≤P_Nρ^{p−1/2}, vanishing for p>1/2. All p>0 both-error paid. No coefficient b_f moment needed for these terms because ||h_f|| bounded directly. Remaining h_f E_c K_I E_d h_g† uses only old self-height matrix T E_c K_I E_d T† with actual common b_f,b_g. Coherent row repetition/saturation yields T K_I=K_I T†=0, but it does NOT vanish under independent native height masks. In particular a near-tied hybridized localized branch may survive this reduction. This isolates geometry-free old-span obstruction, not generic closure or score.
