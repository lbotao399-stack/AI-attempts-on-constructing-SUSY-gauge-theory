# Conditional Polyakov total variation from four unmarked reserve links

This is a product-reference comparison for one retained SU(2) temporal column at a fixed actual exterior. It does not claim product structure of the physical law. It upgrades the individual Fourier estimate in B085_AP_ANOVA_DAMPED_NONABELIAN_FOURIER.md to total variation, even when the physical likelihood is unbounded, by discarding only its dependence on four explicitly chosen reserve links.

Let p=⊗p_i and let h≥0 be the square root of the normalized physical/reference density. Let G be a deterministic set of m≥4 good reference links at this exterior, with SQRT densities in H¹(SU(2)), I_i≤I_* their Fisher energies. Normalize the metric so irreducibles of spin label j≥1 have Casimir j(j+2), or absorb a fixed factor in constants. Set J_i=||Q_i h||², τ_k=||(1−H_k)h||² in the notation of the ANOVA estimate. Choose four indices R⊂G with the smallest J_i, and put f=H_k ∏_{i∈R}P_i h. These are commuting orthogonal projections, so
\[
 \eta:=\|h-f\|^2=1-\|f\|^2
 \le \tau_k+\frac4m\sum_{i\in G}J_i.
\]
This does not replace the original h by a product; f may have arbitrary retained dependence on every other link. The positive but subprobability measure f²p has total mass 1−η, and \(\|h²-f²\|_{L¹(p)}\le2\sqrt{\eta}\).

For the pushforward of f²p under the ordered link product, integrate the four reserve coordinates inside the ordered matrix product. These give fixed matrices \(M_{i,j}=\mathbb E_{p_i}\rho_j(g_i)\) at their actual positions, not at the front or back of the product. Damp every other coordinate by \(D_i=P_i+Q_i/2\), as in the one-coefficient proof. A fixed reserve matrix commutes with every coordinate damping, so for arbitrary unit vectors,
\[
 \|\widehat{(f²p)_\mathrm{prod}}(j)\|
 \le 4^k\|f\|²
 \prod_{i\in R}\|M_{i,j}\|
 \exp\!\left[-\frac3{128}\sum_{i\notin R}(1-\|M_{i,j}\|²)\right].
\]
The Fisher estimate for the good unreserved sites gives all nontrivial j a sum ≥c(m−4)/(1+I_*). The high-spin Fisher bound on the four reserve factors gives \(\prod_{i\in R}\|M_{i,j}\|\le\min(1,C\sqrt{I_*}/\sqrt{j(j+2)})^4\); this also holds in the zero-Fisher limit by Haar orthogonality. The Peter–Weyl series is thus absolutely uniform, since the trace costs at most d_j=j+1 and the Fourier inversion coefficient adds d_j. Split the sum of \(d_j²\min(1,C\sqrt{I_*}/\sqrt{j(j+2)})^4\) at \(j\asymp1+\sqrt{I_*}\); it is bounded by \(C(1+I_*)^{3/2}\). The high-end tail is summable, exactly where three such factors would give a harmonic series in this approach. Completeness identifies the continuous density of the projected pushforward with this uniformly convergent expansion, including scalar coefficient 1−η. Therefore
\[
 d_\mathrm{TV}((h²p)_\mathrm{prod},\mathrm{Haar})
 \le \sqrt{\eta}+\tfrac12\eta+
 C(1+I_*)^{3/2}4^k \exp[-c(m-4)/(1+I_*)].
\]
The first two terms are the subprobability comparison and lost constant. Positivity is only needed for the normalized actual law, not f itself, which is squared.

Consequences. On adequate conditional exteriors with \(I_*=O(\beta)\), \(m/(1+\beta)\gg\log\beta\), choose \(k\) a sufficiently small constant fraction of \(m/(1+\beta)\) (floored). Actual native influence sum \(o(m/(1+\beta))\) then suffices for TV=o(1) by first-order ANOVA; sharp target \(O(\beta^{-2})\) instead requires actual \(\eta=O(\beta^{-4})\) and a sufficiently large exponential margin. Treat each original marked density with its own normalizer. The original likelihood influence and control of deficient true exteriors remain separate; the result gives no RP, signed odd orientation, or physical soft-mass conclusion.

Exterior averaging. If only a measurable subset of exteriors has the stated deterministic reference supply, apply the theorem conditional on each such exterior, and integrate against the original exterior marginal. Total variation is convex under mixtures, so the conditional failures outside that subset cost at most their true exterior probability; the square-root term integrates to at most the square root of average eta. If the receiver gate sieve bounds only a particular event on deficient exteriors rather than their full mass, the resulting error controls that event, not full unconditional per-column TV. No conditioning probability is discarded.
