# Hard-shell matching: differential gap accuracy versus original Ward scale

The repository's stage45 transverse-fermion-line calculation is a formal Gaussian self-energy calculation on |m|≤M/N, not an estimate for the full compact measure on |m|=O(1/β). Even a hypothetical O(β^-2) uniform error in effective energy gaps would not suffice at the original clock.

## Exact AP-algebra counterexample (not a gauge or Haar counterexample)

Take t=N/3, two positive transfer gaps g_A,g_B, U_i=e^(-tg_i), R_i=e^(-(N-t)g_i). At each gap the forward complete source has equal positive weight in both spins. At A the electric mark is the full plus-spin component and the magnetic mark is the full minus-spin one. At B interchange electric and magnetic. Reverse spin under the AP reflection rule. Independent outer products in the two spins give these PSD folded Grams; disjoint ground-to-excited transitions with energy gaps g_i realize the weights in abstract diagonal positive transfer, and the original reflected clock convention supplies the same two arcs. All other components have zero source weight. With the common vacuum factor suppressed, this gives p_+=p_-=p=U_A+R_A+U_B+R_B, Q_+=U_A+R_B, Q_-=R_A+U_B.

Use the exact centered stencil: ∂U_i=−sinh(g_i)U_i and ∂R_i=+sinh(g_i)R_i. At t<N/2, ∂p<0. The original ordered two-spin polynomial gives D=−2p∂p>0 and
\[
\frac{P}{D}=\frac{\partial Q_+-\partial Q_-}{p}
=\frac{-\sinh(g_A)(U_A+R_A)+\sinh(g_B)(U_B+R_B)}{U_A+R_A+U_B+R_B}.
\]
All sources and the clock remain unchanged when energies are altered. Equal gaps g=1/β give zero. For g_A=g−β^-2, g_B=g+β^-2 the second-to-first pair ratio is at most exp(−2N/(3β²)); swapping gaps gives the opposite dominance. The Ward ratios are respectively −1/β+O(β^-2) and +1/β+O(β^-2). Also D/p² is uniformly of order 1/β in both, by the same exponential control of the reverse arc. Thus the comparison fails without making the Ward determinant abnormally ill-conditioned relative to its actual current and derivative scales. This only refutes an inference from uniform gap accuracy and ordinary transfer positivity, not the desired hard-shell sign for interacting Wilson SYM.

## A quantitative replacement target on the original measure

After the common shift has been resummed and the source amplitudes are matched, suppose only differential energy errors δ(x) remain on the matched positive source spectral measure, with both old and new gaps at least a≥0. Let L(x) be the ratio of the AP pair kernels W(g+δ)/W(g), W(g)=e^(-tg)+e^(-(N-t)g). Then
\[
 \operatorname{osc}\log L \le
 t\operatorname{osc}\delta+2\log(1+e^{-(N-2t)a}).
\]
Indeed write the ratio as e^(-tδ) times the ratio of the two AP brackets; each bracket log lies between 0 and log(1+e^{-(N-2t)a}). The same bound gains only an additional oscillation of the log-amplitude ratio if amplitudes are not identical but comparable. For normalized spectral probabilities ν=Lμ/μ(L), the sharp abstract inequality is
\[
 \|\nu-\mu\|_{\mathrm{TV}}\le \tanh(\operatorname{osc}\log L/4).
\]
To prove it, bound E[(L−M)_+] for M=E L by the chord over [ℓ,u]; after dividing by M this gives (u−M)(M−ℓ)/(M(u−ℓ)), maximized at M=√(uℓ). Zero gaps can be retained by using the exact L instead of the sufficient tail bound. For any paired-reader f with a bounded range the projected error is therefore ≤osc(f)·TV, plus the direct change in f at matched labels. This is a sufficient conditional control, not an assertion of label/amplitude matching or an integrated signed Wilson estimate. When the low-gap reader oscillation is ~β^-1, oscillation o(1/N) in differential gap error and a negligible AP correction give the required o(β^-1) projected error; ordinary uniform O(β^-2) does not. Alternatives are bounding the signed covariance directly under the tilted actual measure or a one-sided pointwise projected residual. Keep signs, marks and independent histories before applying these ideas to the full determinant.
