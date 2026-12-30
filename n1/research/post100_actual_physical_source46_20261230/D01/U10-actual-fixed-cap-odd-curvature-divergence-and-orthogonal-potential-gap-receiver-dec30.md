# Actual fixed-cap odd curvature divergence and orthogonal Fourier potential receiver for compact opposite gap

Signed /root/d01_low. Source-only refinement of exact c97ba659ebb171d733e2a6a0780fa64996b88ec0749b1e0d0515342944254a8f (NP ACCEPT), actual compact AP patch ae76, and actual critical shell gauge of U10/NP. No physical prevalence or score. This replaces the remaining odd-square by a precise COVARIANT DIVERGENCE of actual midpoint chord curvature and a small fixed-cap derivative error; then improves the finite-cap discrete potential receiver by keeping orthogonality of low/high GRADIENTS. A conditional compact gap now only needs a measured opposite-chiral effective potential bound, not shrinking sup raw curvature on the entire core.

## 1. Exact odd local divergence on true links

Use all c97 actual conventions, δ≤1/60, c_δ=√(1−δ²/4)≥.99, Hermitian O=iΣ_i γ_i[W,s_i]. For i≠j define true oriented shift P=T_j^ε T_i^η, Qpath=T_i^η T_j^ε, actual loop L=P Qpath†, midpoint curvature B=L^1/2−L^-1/2, parallel midpoint R=L^1/2 Qpath. The same definitions apply to both orderings (reverse order exchanges P/Qpath, leaves midpoint R exactly the same). Exact odd operator
   O=−(1/4)Σ_{i≠j,εη} η γ_i B_{ji}^{εη} R_{ji}^{εη}.              (1)
There are 48 terms, each coefficient ±1/4. Define the ACTUAL multiplication at a site
   O_0=−(1/4)Σ_{i≠j,η} η γ_i
             [ B_{ji}^{+,η}− T_j† B_{ji}^{+,η} T_j ].                 (2)
This is the literal same sum obtained from (1) by replacing each endpoint midpoint R with identity. Indeed
   L_{ji}^{−,η}=T_j† (L_{ji}^{+,η})^-1 T_j
as exact ordered shift words, so real principal half-chord B_{ji}^{−,η}=−T_j† B_{ji}^{+,η} T_j. This proves (2) is a covariant backward difference in direction j of the genuinely signed edge/corner curvature. It is a Γ-odd anti-Hermitian multiplication, not a physical continuum force or a Hermitian part of O by itself; only its squared norm is used. No linear term claimed zero on arbitrary hard fields. On truly covariantly constant half-chord curvature it vanishes exactly.

True midpoint diagonal displacement estimate c97(4),(5), doubling the unordered pairs to ordered, gives
   ||(O−O_0)v||² ≤ (3δ²/c_δ)(24G²−8<v,O_rb v>)
                  ≤ (3δ²/c_δ)[(24+6δ)G²+2<v,W_2v>].                 (3)
The coefficient3 is precisely 48/16 in Cauchy, and (2) of c97 pays the orbital sign. Numerically at δ≤1/60 the G² coefficient≤.0203 and the W_2 coefficient≤.00169. Thus
   ||O v||²≤2||O_0v||²+.0406 G²+.00338<v,W_2v>.
Insert into c97(8); the weakened rigorous rounded bound for actual exact chiral zero is
   .912 G² ≤ <v,P_σ v>,                                              (4)
   P_σ=1.076 (V_σ+.255 W_2) +1.12 O_0†O_0 on chirality σ.
Every operator here is actual local multiplication except kinetic G, and V_σ=√(8/3)|F_mid^σ|. Check .935−.56·.0406=.912264>.912 and 1.076*.253+.56*.00338<1.076*.255. The same arbitrary chiral-vector extension of c97 gives the inequality with additional C[d²+(G+P_2)d], d=||Du||. For true bounded-energy compact core and AP anchored scalar Sobolev as in ae76, P_2≤C G and this is o(G²) for d=o(G). No α derivative in bare gauge variables or expectation assumption.

## 2. Stronger exact sharp low/high potential estimate retaining energy orthogonality

Let g≥0 scalar on true ℤ⁴, compactly supported (zero extension from actual short lift), let V≥0 finitely supported, discrete Dirichlet energy G_g²=Σ_i||g(·+e_i)−g||². For 0<θ<π/2 use exact orthogonal rectangular Fourier projections g_l and g_h on the same infinite cubic lattice, |p_i|≤θ for low. Their gradient energies obey exactly G_l²+G_h²=G_g². For low modes the Euclidean band-limited interpolation has same nodal samples and fourth-power equality
    ∫_{ℝ⁴}|g_l^{cont}|⁴ = Σ_{x∈ℤ⁴}|g_l(x)|⁴.
Indeed the Fourier support of |g_l^{cont}|² lies in [-2θ,2θ]^4 strictly inside the Nyquist cube because θ<π/2, so integer sampling has exact L² norm by Fourier periodization. Justify smooth approximation in compact Fourier box with L² and L∞ convergence; fourth powers also converge. Continuum gradient energy ≤r(θ) G_l² where r(θ)=(θ/(2 sin(θ/2)))² by the monotone sin ratio for each coordinate. Sharp Talenti C_S=3/(4π√6) thus gives
   ||V^1/2 g_l||²≤ C_S r(θ)||V||_2 G_l².
For any high frequency at least one |p_i|>θ, hence
   ||V^1/2 g_h||²≤ ||V||∞/[4 sin²(θ/2)] G_h².
Use triangle in V^1/2-weighted Hilbert space followed by Cauchy on TWO ORTHOGONAL GRADIENT ENERGIES, not bounding each by G_g² separately:
   Σ_x V(x)|g(x)|²
   ≤ [ C_S r(θ)||V||_2 + ||V||∞/(4 sin²(θ/2)) ] G_g².              (5)
This is a finite quantitative potential form for arbitrary fixed cap, without making the false sharp full discrete Sobolev assertion. For any θ the bound is explicit; can optimize θ using actual measured potential norms. No assumption V smooth or its Fourier modes low. At weak cap, one can choose θ→0 and recover previous asymptotic sharp coefficient with a smaller residual.

## 3. Actual conditional fixed-cap compact opposite gap receiver

On the actual auxiliary compact AP patch ae76, gauge links flat outside a ball of radius 2R, all actual fundamental link chords meet original admitted fixed cap (not necessarily δ→0 on the core). Its actual total action is bounded independently R; ae76 true AP anchored global diamagnetic + ordinary Sobolev apply. Let
  V_eff,σ(x)=1.076(V_σ(x)+.255 W_2(x))+1.12 ||O_0(x)||².
This nonnegative scalar bounds exact P_σ on the indicated chirality. It is supported in actual core plus fixed microscopic stencil margin. All curvature and divergence values are those of the exact actual proof-native compact overlapped field, not another continuum connection. Same fixed large C0 compact AP period n'≈C0 R and logarithmic cutoff η=1 on this support, zero outside injective cube, gives exact ∥grad(η|v|)∥≤(1+ε_C0)G(v), ε_C0→0 by the original ae76 derivation for actual diamagnetic and AP anchored Sobolev, independent raw cap. Apply (5) to actual zero-extended η|v|. If for the chosen chirality τ there is a fixed θ∈(0,π/2) and margin α>0 such that uniformly late
   C_S r(θ)||V_eff,τ||_2 + ||V_eff,τ||∞/[4 sin²(θ/2)] ≤ .912−α,     (6)
choose C0 large enough so the cutoff loss is less than half this strict margin. For arbitrary actual chiral τ vector on compact patch, (4) including d correction then gives
   c G² ≤ C(d²+Gd)
because P_2≤C G by actual bounded action and original diamagnetic Sobolev. Young implies d²≥c' G²≥c'' n'^-2 ||v||². This is a real opposite-chirality gap donor on the named actual class, independent of weak-core δ→0. It tracks the specific chiral midpoint curvature, true quadratic chord and actual local curvature divergence, rather than paying all hard curvature indiscriminately.

Consequently if actual simple charged σ zero is genuinely localized in the inner core with tail o(1), actual small-energy buffered shell and compact truncation are supplied as ae76, and (6) holds for τ=−σ on that actual constructed compact patch, the cutoff σ vector has d=o(1/R), forcing an actual nonzero compact index by the true GW opposite-height pairing. Original exact untwisted index4 action lower 2π²/e then contradicts compact total action<E_*<2π²/e. This is a deterministic extension of the actual weak-core exclusion to cores satisfying (6) even if their maximum raw chord does not tend to zero. It is not automatic from total energy and admitted cap alone: actual opposite chiral potential, especially the covariant divergence, may be too large. No quantified occurrence under p_* or original physical trace has been established. The intended remaining donor is the true same-law charged-weighted effective potential or a further deterministic bound sufficient for (6), not an unsupported small-field assumption.
