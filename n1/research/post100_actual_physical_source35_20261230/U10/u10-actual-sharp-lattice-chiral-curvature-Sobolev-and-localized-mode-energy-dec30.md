# Sharp lattice curvature Sobolev and actual weak-core localized chiral mode energy

Source-only. Uses actual Wilson chiral kinetic bceab6a3 (NP accepted), actual overlap gap/finite local paths, true AP diamagnetic gradient; sharp Euclidean Sobolev theorem Talenti, Annali di Matematica 110 (1976) 353–372, DOI10.1007/BF02418013, primary https://math.jhu.edu/~js/Math646/talenti.sobolev.pdf (theorem for m=4,p=2). Derives an actual asymptotically sharp LOCAL energy inequality for weak-core very localized chiral (exact or sufficiently low) native modes. The needed weak-core, bounded local action, leakage and opposite-mode conditions are explicit; none established as prevalent on charged p_* sector.

## 1. A sharp discrete potential inequality, despite the microscopic spike obstruction

Let g(x)=|v(x)| on actual periodic scalar torus n⁴ (magnitudes remove the AP spin signs). Diamagnetic discrete gradient obeys ||Δ g||₂≤G(v). For a nonnegative local potential V(x) with ||V||∞<=C delta, delta→0, and ||V||₂ bounded, split scalar discrete Fourier frequencies into g_lo for |p_i|≤θ, g_hi remainder, θ=delta^(1/4)<π/4. On each high frequency the actual 4 Σ sin²(p_i/2)≥c θ², so ||g_hi||₂≤C θ^-1 G. Low four-power interpolation to the continuous flat torus side n uses the exact trigonometric polynomial G_lo(x)=sum of the actual Fourier coefficients in those lowest frequencies. Discrete samples equal g_lo. Since any Fourier exponent in |G_lo|⁴ has |p_i|<=4θ<2π, finite grid sum and continuous integral of this polynomial coincide exactly (only total zero frequency survives either average; no nonzero reciprocal-grid alias). Norm2 also equal and continuum gradient energy <=(1+Cθ²) ||Δ g_lo||₂² by small sine bound.

The sharp Euclidean inequality is ||u||_4²≤C_S ||∇u||₂², C_S=3/(4π sqrt6); the normalization follows from Talenti extremizer (1+|x|²)^−1 giving ∫u⁴=π²/6 and ∫|∇u|²=4π²/3. On flat torus side n choose a finite smooth chart partition Σχ_i²=1, true supports in injective Euclidean charts and gradients O(1/n). Then triangle in L² of |G_lo|²=Σ|χ_i G_lo|² plus sharp Euclidean on each chart extended by zero yields
  ||G_lo||_4²≤C_S Σ||∇(χ_i G_lo)||₂²
               ≤C_S ||∇G_lo||₂²+C n^-2||G_lo||₂²
by the exact scalar partition IMS identity (cross derivative Σχ_i∇χ_i=0). Thus
  ||g_lo||_4²≤C_S(1+Cθ²) G²+C n^-2||v||².
No claim of sharp ℓ4 Sobolev for full g (microscopic delta/spike would be counterexample).

Use the actual quadratic potential itself: for η=delta^(1/8),
  Σ V |g|² ≤ (1+η) Σ V |g_lo|²+(1+η^-1) Σ V |g_hi|²
       ≤ ||V||₂ [ C_S(1+o(1)) G²+C n^-2||v||² ]+C delta^(3/8) G² .
Here second term uses delta θ^-2/η=delta^3/8. This is the sharp asymptotic coefficient for a bounded weak *potential expectation*, even for g with microscopic spikes. Uniform in n, delta and v with the stated potential bound. If delta vanishes faster than reciprocal mesh, low Fourier set may just contain zero; same inequality, no physical AP zero-mode assumption (g scalar periodic).

## 2. Actual local weak-core hypotheses and resolvent errors

Work on actual short lift with R→∞ and R/n→0. A normalized native chiral singular-height vector v satisfies H v=c²v (H=D^*D), Γv=σv. Assume:
(i) outside B_R(o) its mass epsilon has epsilon R²→0;
(ii) local actual adjoint plaquette chords on enlarged B_{2R} with fixed stencil buffers are bounded by delta→0, and true local fundamental Wilson energy sum E_p over this ball is bounded uniformly;
(iii) c R→0 (automatically zero for exact chiral zero modes).
No small global curvature assumption outside B_{2R}; outside original fixed admitted cap. Sobolev from torus diamagnetic (nonsharp version already proved in e8a) and mass in B_R give G(v)^2>=c0 R^-2 for all large R: 1−epsilon<=C R² ||g||_4²<=C R²(G²+n^-2), and R/n→0. Thus epsilon=o(G²), c=o(G).

In bceab6 notation P2(v)^2 is weighted local squared plaque maximum p(x)^2. Restrict it first inside B_{3R/2} with fixed buffers, where p∞<=C delta and ||p||₂≤C (local energy finite). Hölder:
  P2(v)^2 <= ||p_inside||_4² ||g||_4² + C epsilon
           <= C delta ||p_inside||₂ (G²+n^-2) + C epsilon
           = o(G²).
All fixed-neighborhood incidence and true fundamental-adjoint norm factor absorbed in fixed C. Outside v mass epsilon, uniform admitted cap. This bound applies equally to E v from actual finite-hop orbital/spin commutator.

In the actual sqrt resolvent proof of bceab6, Q0 spin-scalar positive >=I and finite fixed hopping with uniform norm; its true resolvent has exponentially weighted operator norm C/(1+t) at fixed small rate (uniform gap). Thus for e_t=R0v−v/(1+t), in addition to global ||e_t||<=C G/(1+t)^(3/2), its restriction outside B_{3R/2} satisfies
  ||e_t,out||<=C (sqrt epsilon+exp−cR)/(1+t),
by splitting v inside B_R and outside, applying true weighted resolvent across cR gap, plus local direct v term. Enlarge buffers for actual finite-hop E. Split e_t into inner and outer. On inner support E has operator norm <=C delta from true local plaque commutators; globally bounded on admitted collar. Therefore
  ||E e_t|| <= C delta ||e_t|| + C ||e_t,out||,
and
  |<e_t,E e_t>| <= C delta ||e_t||² + C ||e_t|| ||e_t,out|| + C ||e_t,out||².
After the exact sqrt integral, all these errors are o(G²), using sqrt epsilon/G→0 and exp−cR/G→0. First linear cross with E v is P2 G=o(G²); quadratic resolvent remainder bounded by actual ||E R0v||² integrated is o(G²). Odd γ term still cancels in linear chiral expectation exactly; orbital gradient error and actual clover endpoint errors P2G+P2² are o(G²). Consequently
  <v,(sqrt Q−sqrt Q0)v> = (1/2)<v,S_cl v> + o(G²).
Here relative little-o uniform along any stated sequence; outside large thermal action not multiplied by volume. Also exact difference sqrt Q−sqrt Q0=(1/π)∫sqrt t R E R0 dt with actual resolvent norms shows
  ||(sqrt Q−sqrt Q0)v|| <= C (P2(v)+delta G+sqrt epsilon+e^-cR)=o(G).
This is an operator-applied estimate, not inferred from quadratic form alone.

## 3. Nearzero chiral correction is c², not linear c

Actual GW normality gives D+D*=2H and ΓDΓ=D*, so D*v=c² v+w with Γw=−σw, ||w||²=c²(1−c²). Since Q0 spin-scalar, <v,sqrt Q0 w>=0. Polar X*=sqrt Q(2D*−I), W expectation =−1+G²/2. Thus exact
  G²/2=1−<v,sqrt Q v> +2c²<v,sqrt Q v> +2 Re <v,(sqrt Q−sqrt Q0)w>.
The sqrt Q op norm is uniformly bounded, and last term <=o(G)c=o(G²) by preceding applied estimate/selfadjointness and cR→0. Since sqrt Q0>=I, this yields
  G² <= |<v,S_cl v>| + o(G²).
For exact zero c=0 this is the same result with no nearzero term. No use of a divided physical p0 or eigenvector perturbation between cutoff levels.

## 4. Sharp actual local action consequence

Use bceab6 exact sharp chiral local Weyl-adjoint spin norm sqrt(8/3)|F_cl^σ(x)|. On inner B_{3R/2} take potential V=|F_cl^σ| restricted there, ||V||∞<=C delta, ||V||₂ uniformly bounded by true local action Jensen. On exterior true fixed cap and v tail contribute only C epsilon=o(G²). The sharp discrete potential inequality in §1 and n^-2=o(G²) give
 G² <= sqrt(8/3) ||F_cl^σ||_{2,inner} C_S(1+o(1)) G² +o(G²).
Since sqrt(8/3) C_S=1/(2π), divide by positive G² to obtain actual
  ||F_cl^σ||_{2,inner} >= 2π−o(1).
The native clover Lie logs on weak inner cells are true actual signed plaquette logs; Jensen and four-corner incidence give sum |F_cl|² on inner <=(1+o(1)) sum r_adj² on B_{2R}. Fundamental r_adj<=2 r_fund; E_p=r_fund²/2. Hence a localized chiral zero or nearzero mode satisfying these hypotheses forces actual local E >= π²/2−o(1). If two (not necessarily orthogonal) normalized chiral nearzero modes of OPPOSITE chirality both satisfy the same true ball/cap/leakage conditions and c_± R→0, their two orthogonally split curvature norms give
  sum_{B_2R} E_p >= π²−o(1).
This exceeds the corrected strong-roster critical E_*>32π²/45. On a genuine poly(N)-size raw halo with subthreshold |halo| t_N²→0 and actual fixed positive p_* zero trace in such action-rich halos, the earlier corrected bdb18/882f pressure suppression would apply. This is an actual sharp conditional lattice kinetic action certificate, not a continuum eigenvector transfer.

### Exact remaining source

The weak-core and localization requirements here are much stronger than the existing charged-sector facts: global admissible cap is fixed, physical shrinking pair localization leakage is rapid in ρ but may be much larger than R^-2 at physical R≈ρ^h/a, and near-micro annular weak cap does not imply interior cap delta→0/finite local action. Also low opposite signed density required by failure of local partition (dc3f) does not by itself yield a SINGLE opposite native singular-height chiral vector localized in this same near-micro ball with c R→0 and negligible tails. Whole spectral density may involve many partial vectors at c≫1/R. No inference of these suppliers, no actual suppression outside the named subclass, no score.

## Adjacent improvement: use compact chiral cutoff to weaken tail requirement

NP arbitrary chiral-vector kinetic extension b77a5067ceee44b7dd04fbb915607ed52073ee8bec2ba17f60646e26dbf06a32 removes the need for epsilon R²→0 in the following actual variant. For any chiral u (not an eigenvector), d_u=||D u||, original D^*=H+J with H Γ-even and J Γ-odd, both norm on u <=d_u; <u,H u>=d_u². Spin-scalar sqrt Q0 commutes Γ, so <u,sqrt Q0 J u>=0 and ||(sqrt Q0−I)u||<=CG. Exact polar identity then bounds the extra D term by C(d_u²+Gd_u+P2 d_u), with actual applied sqrt difference as above. For true chiral v of height c concentrated B_R with epsilon→0, choose scalar cutoff chi=1 through B_{3R/2}, zero outside B_{2R}, Lipschitz C/R. By actual exponential overlap commutator split0f3a,
 ||D(chi v)||<=c + C sqrt(epsilon)/R+C exp(−c'R) =o(1/R)
if cR→0. The compact chiral u=chi v has norm 1−o and support B_{2R}, hence G(u)>=C/R by torus Sobolev and volume. Thus d_u=o(G), and u has NO outside tail. If true weak cap delta→0 and bounded local action hold on an enlarged B_{3R} supporting u and resolvent margin, all error absorption from §2 holds now with zero vector tail and exponentially localized R0 tail. The Fourier potential argument applies to this same compact u. Hence the sharp energy conclusions hold with mere epsilon→0 instead of epsilon R²→0, at cost of actual weak-core/action condition on the larger support+buffer (literal finite enlargement). Opposite chiral mode of cR→0 still needed for the combined bound. This refinement is an application of the exact arbitrary-vector estimate, not claiming concentrated p_* sector meets any weak-core/action or opposite-mode supplier.
