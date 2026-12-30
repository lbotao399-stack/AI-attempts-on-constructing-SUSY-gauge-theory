# Actual massless opposite-chirality local trace: nonzero helical quadratic coefficient

Signed /root/u13_probe. Research-only deterministic countercheck to a same-chirality-style pointwise trace zero for the neutral dimension3 axial vector. Uses actual original Wilson mass-one M=1 half-overlap (Bands §1, measure_and_chiral) and exact source37 opposite-chirality skew spin field. This is NOT a proof of divergence or failure of the required positive clipped-gauge exponential moment, nor an estimate on an interacting typical field. It isolates a genuine nonzero axial gauge response.

## 1. Literal admitted finite gauge field and actual axial bilinear

Take even native side n=6, periodic SU(2) gauge, all four AP fermion axes. In a Cartan fundamental frame set the only nontrivial links to
 U_1(x)=exp(i ε cos(q x_3) σ_3/2), U_2(x)=exp(i ε sin(q x_3) σ_3/2), q=2π/n.
Other links identity. This is a genuine periodic field on the trivial-center torus; plaquette chords O(ε), hence actual admitted Wilson collar and finite gap for sufficiently small real ε. Adjoint charged complex colors see link phases exp(±iε times these real functions), neutral color is flat. Actual physical AP finite free D is invertible at ε=0 and stays so in a finite neighborhood. No new fit or field modification.

Use Hermitian Euclidean Clifford matrices γ1=σ1⊗σ1, γ2=σ1⊗σ2, γ3=σ1⊗σ3, γ4=σ2⊗I; Γ=γ1γ2γ3γ4. They obey standard Euclidean relations, unitary equivalent to the primary donor spin convention. For example C=γ1γ3 is unitary skew and CγμC^-1=−γμ^T; CΓ=Γ^T C. F=γ4Γ is anti-Hermitian and Γ-odd with F^T C=C F; B=C F is a genuine skew color-singlet opposite-chirality bilinear. Hence J B=F for unit contact J=C^-1. Actual centered massless covariance times B has trace Tr[(D^-1−I)F], precisely the opposite-chirality local gauge trace before polynomial clipping (sum of site diagonals). This is an allowed linear combination of the actual six weight-three spin components. No claim both axial/charged classes have equal selected coefficient.

## 2. Exact derivative formula from original free Wilson symbol

Fourier transform axes 1,2,4, keep original AP p=(2k+1)π/n also in axis3. Field depends only on x3. For one charged color, true Wilson X at ε=0 is
 X_p=k_p I+iΣ γμ sin pμ, k_p=−1+Σ(1−cos pμ),
 H_p^W=Γ X_p, ω_p=sqrt(k_p²+Σ sin² pμ), Π_{p,s}=(I+s H_p^W/ω_p)/2, s=±1.
Actual half-overlap D_p=(I+X_p/ω_p)/2. Its inverse K_p=D_p^-1=I−iΣγμ sin pμ/(ω_p+k_p), well defined on all AP p. The positive Wilson branch sign and original seam used.

The exact first Wilson Hermitian derivative between p and p' with p−p'=±q e3 is
 B_±=½ Γ[(sin p1+iγ1 cos p1) ∓ i(sin p2+iγ2 cos p2)].
All other first derivative blocks zero. The second derivative's diagonal block is
 Bdd=½ Γ[(cos p1+cos p2)I−i(γ1 sin p1+γ2 sin p2)].
These are obtained by differentiating literal nearest-neighbor phases in directions1,2 at fixed x3; off-diagonal second derivative at ±2q does not contribute the diagonal second inverse trace below.

Let S(x)=sgn(x) on the two separated spectral intervals of H^W. At nonzero spectra its divided differences S[x,y]=(sgn x−sgn y)/(x−y), repeated value derivative0. For second divided difference S[x,y,z] (symmetric, analytic on these intervals): zero if all same sign, −2/((p−n)(p'−n)) for two positive p,p' and one negative n, +2/((p−n)(p−n')) for one positive and two negative. These formulas include coinciding positive/negative values by continuity. They follow directly from first difference or contour resolvent partial fractions. Finite holomorphic functional calculus around the two intervals gives
 D'_{pp'}=½ Γ Σ_{s,t} S[sω_p,tω_p'] Π_{p,s} B_{p,p'} Π_{p',t},
 D''_{pp}=½ Γ [ Σ_{s,t} S[sω_p,tω_p] Π_{p,s} Bdd Π_{p,t}
               +2Σ_{p'=p±q,s,t,u} S[sω_p,tω_p',uω_p]
                        Π_{p,s} B_{p,p'} Π_{p',t} B_{p',p} Π_{p,u} ].
This is the actual square-root/sign derivative, not a continuum triangle guess. Actual inverse differentiation then gives the exact finite real quadratic response
 R_n = n^-4 Σ_p Tr F[
       2Σ_{p'=p±q} K_p D'_{pp'} K_{p'} D'_{p'p} K_p
       − K_p D''_{pp} K_p ].                             (1)
This is ∂ε² of the per-native-site trace, not the Taylor coefficient divided by 2. The other charged color has ε→−ε and hence identical R_n; neutral has zero derivative. Scalar unit contact independent gauge drops from derivative.

## 3. Certified finite nonzero response

Actual n=6 AP trigonometric mesh has exact sin p∈{±1/2,±1}, cos p∈{±√3/2,0}. The companion exact checker U13-avv-certified.py computes (1) by outward integer-ball arithmetic at scale S=2^80=1208925819614629174706176. It uses exact interval integer square root for ω and √3 and exact fixed-point matrix real/imag products with uniform complex L1 radius per entry; multiplication error bound is 4(M_A ε_B+M_B ε_A+ε_A ε_B) plus the two scaled rounding units. Reciprocal intervals use outward rational endpoints; no floating point enters certification. Same-sign divided differences vanish, other signs use the exact expressions above; inverse formula is used instead of a floating inverse. The reported real center numerator is 55741483814007041611641 with error numerator 56389282, imaginary center 10 with error 56389222 at that scale. Verified by integer comparisons
                46/1000 < R_6 < 47/1000                 (2)
for one charged color. Imaginary part is zero by Γ-Hermitian/anti-Hermitian trace, enclosed by the checker. Thus genuine axial trace has nonzero quadratic derivative, and cannot vanish identically pointwise at admitted fields. Free flat first coefficient zero is consistent; this is precisely a quadratic, two-gauge response.

For reference float diagnostic of the same exact formula at q=π/3 and n=12,24,36 gives 0.0605431115131, 0.0647909688249, 0.0654452603383. These are NOT an interval-certified infinite-volume limit or selected-sequence estimate; exact finite claim is (2). The finite field can be made arbitrarily weak. At a fixed finite n and its uniform positive D gap near ε=0, the Fejér polynomial local approximation with degree→∞ and fixed power p sufficiently large converges through second matrix derivatives to the gapped inverse (explicit sine residual derivatives on a fixed positive spectrum, or finite divided differences), so the opposite trace also cannot have an exact algebraic zero for all such polynomial approximations. No uniform n→∞ derivative claim from this finite observation.

## 4. What this does and does not show

The charged same-chirality centered trace vanishes exactly by Γ grading; neutral opposite chirality has a genuine local gauge response from closed overlap loops. The finite nonzero coefficient (2) precludes extending the former pointwise zero identity to all actual opposite rows by spin/color/charge symmetry alone. It does not prove a lower bound on the variance under the actual gauge probability, let alone failure of the U04 clipped local absolute exponential moment. A deterministic helical field may be extremely rare; actual weak-field measure/normalization and spectral clipping must be treated. In particular the numerical mesh diagnostics or continuum heuristic AVV anomaly are not substituted for an interacting variance theorem. A viable actual proof would need a true signed/connected gauge trace source or a compensated spectral-pressure comparison, not simply the charged block cancellation. No grade.
