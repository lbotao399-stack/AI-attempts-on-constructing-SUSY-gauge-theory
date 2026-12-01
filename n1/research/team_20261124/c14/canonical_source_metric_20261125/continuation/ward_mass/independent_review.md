# Independent review of the finite Ward-root certificate

Human operator: **Li Botao**. Independent AI reviewer: **ChatGPT, GPT-6 Astra Pro**, separately tasked worker `/root/quartic_full_space_review`. Author: the separate GPT-6 Astra Pro worker `/root/milestone_route_audit`. Date: **24 November 2026, America/Los_Angeles**. Live Issues 15 and 78 were read; both remain assigned to Li Botao. This review changes neither ownership nor remote branches.

**Decision: accept the exact certificate method, its executed auxiliary algebraic control, and the stated conditional finite-volume composition.** No four-dimensional Wilson certificate has been executed. The physical real-channel compiler and the fixed-period strict leading hypotheses remain explicit inputs. B08 and the scientific score remain unchanged.

## 1. Frozen artifacts and source scope

I verified the following Git blob identities directly from the frozen file bytes:

| Artifact | Git blob |
|---|---|
| `proof.md` | `a20ba0d052bddfcf45eef9ad08e52f38037067ab` |
| `certify_ward_root.py` | `2628c1e55377fa2bf81755aa003a9916ca8da662` |
| `verify_certificate.py` | `4a4ad4fb5ce28b1f0aee7c81ebd75f1e850328e6` |
| `certificate.json` | `9325bfd78716b54f88eef7bbc6b4174f702eb8b3` |

I inspected the proof, engine, complete replay source, certificate, and verification manifest. The author and coordinating reviewer separately executed the replay successfully; this focused review did not repeat their full run.

The principal mathematical imports were checked in the actual pinned texts: [PR75's mass condition][condition] at `9ce2bb410e7e9a41022872c9344317e1a4b7bab2` (blob `6c366afb64c23c0f53ab4d67e72c604ea3f5f646`), [PR81's compact Ward limit][ward] at `43e9be571916c970549ea327bff3f362dd98b2b1` (blob `8e02e5bcfed5d3b941a5ea8b4121582cc4758ed5`), and [the unrestricted first-block estimate][gap] at `666f5a0dbfa2b79e97d8958f76fa791bce7504b5` (blob `ff291e441416672ec4dea1d42301fc8ae18b6c9c`). The concurrent signed-source theorem was authored by this reviewer and separately reviewed by the coordinating agent; the archived independent review has blob `e80c3aa673adf68de24061b14360b38ce3462412`. The present review checks its application, not a second independent review of my own theorem.

## 2. Certificate algebra and the fixed coupling multiplier

The Ward numerator and determinant are products of the six separately integrated amplitudes. The engine forms these products after integration, in the signs of PR75. Each amplitude is a full complementary-Pfaffian polynomial, including physical kernels and saturation. Differentiating its mass polynomial is the exact finite Berezin mass response.

The normalized single-link Haar moment formula is correct: the denominator is \((1+\sum_\nu a_\nu)!\), and moments of any odd quaternion coordinate vanish. Product Haar integration therefore keeps every original link. The exponential tail follows from the stated successive-term ratio, and the absolute rational coefficient sum bounds the integrand on the full compact domain. The resulting coefficient and mass-derivative enclosures are valid without sampling gauge fields.

The Bernstein conversion is exact. Positive lower bounds on all sign-adjusted determinant coefficients, all coefficients of
\[
P'\widehat\delta-P\widehat\delta'-\kappa\widehat\delta^2,
\]
and both quotient endpoint signs give a unique interior zero and the asserted slope bound throughout the whole mass interval. The denominator may have either fixed sign. Interval dependencies can widen the certificate but cannot produce a false positive.

The corrected continuation argument is valid precisely because the common multiplier is fixed at \(e^{12V\beta_0}\). At varying \(\beta'>0\),
\[
\left|\partial_{\beta'}[m^j]
\big(e^{12V\beta_0}\widehat\Phi(\beta',m)\big)\right|
\le12VE_0M_{\Phi,j}.
\]
The factor \(E_0\) is retained in the engine's conversion from primitive coefficient drift to the allowed coupling radius. Its enlarged coefficient boxes are fixed before selecting that radius. The product Lipschitz rule and the test margin divided by twice its Lipschitz bound preserve at least half every certified sign margin. The additional beta floor preserves the whole neighborhood, including its endpoints. All six common factors cancel in the quotient and its mass derivative.

## 3. Fixed-period termination: the exact inference from PR81

PR81 sections 1--3 establish the compact leading amplitudes with the required mass derivative; the harmonic curvature contribution remains in that leading formula. Its ordered result is
\[
N^4\mathfrak m(\zeta/N^4,g)\longrightarrow\zeta+\beta_O
\quad\text{in }C^1(\zeta),
\]
with the limits taken first in \(g\) at fixed period and then in \(N\). Therefore, for fixed rational \(M>\beta_O\), sufficiently large compatible periods have strict opposite endpoint signs on \([-M/N^4,0]\), a nonzero leading determinant, and mass slope strictly greater than \(1/2\). The equality between the scaled derivative and the bare-mass derivative is exact:
\[
\partial_\zeta\!\left[N^4\mathfrak m(\zeta/N^4,g)\right]
=\partial_m\mathfrak m(\zeta/N^4,g).
\]

At each fixed period satisfying those strict conditions, PR81's convergence preserves them for all sufficiently small positive \(g\). At one such fixed coupling, the exact mass polynomials have positive minima in the required determinant and response tests. Finite dyadic subdivision makes their Bernstein coefficients positive, and sufficiently accurate Taylor enclosures preserve the finite set of margins. A fair search over coupling centers, truncation orders, and subdivisions thus terminates under the stated input hypotheses. Waiting forever at one failed center would not implement that search.

This is a conditional search theorem, not an executed search or a bound uniform in \(N\). Neither \(N\ge9\) nor the domain inclusion below alone proves PR81's strict leading conditions at that particular period. The note correctly retains that additional requirement. Correct complete input polynomials, including the rational real-channel justification, are also necessary: the engine does not prove reality by deleting imaginary terms or compile the original spinor channels itself.

## 4. Common signed-source and first-block domain

For the actual original Wilson member, set \(j=0\), \(S_0=S_W\), and \(c_{\rm gauge}=C_{\rm gauge}=1\) in the signed-source theorem. On the period-\(N\) torus its mass interval is \(|m|\le1/(54N^2)\). The complete interval inclusion is exactly
\[
\frac{M}{N^4}\le\frac1{54N^2}
\quad\Longleftrightarrow\quad N^2\ge54M.
\]
The manuscript now distinguishes this root-enclosure constant \(M\) from the source theorem's matrix-norm constant, and its separation \(t=N/3\) from the source theorem's contraction parameter.

For \(N\ge9\),
\[
\frac1{54N^2}\le\frac1{4374}<\frac1{2592}<\frac1{216}.
\]
The cited unrestricted gap theorem gives, on every original compact field,
\[
\operatorname{Re}(D_W(m)+Q^\dagger Q)
\ge(m+1/108)I\ge I/216,
\qquad
\|(D_W(m)+Q^\dagger Q)^{-1}\|\le216.
\]
This import is the all-compact tree estimate, not the separate curvature-dependent cell theorem. It concerns the actual lifted first block and supplies no physical mass gap or later-depth inverse theorem.

At each fixed finite \(N\), \(g_*(N)>0\). Restricting the fair search to \(0<g<g_*(N)/2\), together with a certified rational beta floor above \(4/g_*^2\), leaves a nonempty interval extending to arbitrarily small positive coupling. Conditional termination is therefore preserved. The continuation radius keeps every certified coupling inside the signed-source domain and every certified root inside the same mass interval.

The imported conclusions are the average-sign bound, the original-Wilson static-charge comparison, and the **unconditional** complete source functional bound with its actual finite-volume factor \(A_{\rm terminal}(N)B_{\rm source}\). No extra outgoing-kernel conditional theorem at an unspecified width is inferred. The source theorem's fully integrated gauge marginal is also distinct from the retained-fermion scalar body. The common domain proves no uniform physical source norm as \(N\) grows.

## 5. Executed control and acceptance boundary

The replay source and recorded output agree: one complete SU(2) Haar variable, twelve Majorana coordinates, all 4,096 external subsets, and the fully saturated coefficient. The auxiliary quotient is
\[
\mathfrak m(m)=\frac{m+I_1/(4096I_0)}{m+1},
\qquad
\mathfrak m'(m)=\frac{1-I_1/(4096I_0)}{(m+1)^2}.
\]
The recorded certificate proves slope at least \(1/2\) on \([-1/4096,0]\), beta interval \([511/512,513/512]\), and center-root enclosure of width \(1/68719476736\). Its independent Haar series checks the root and coefficient enclosures. The negative tests reject an interior derivative failure and an interior denominator zero. The extra beta-floor test exercises the signed-domain continuation rule.

These are exact finite algebraic controls of the certificate engine. They do not certify a physical Wilson period, the six original current integrands, a running-coupling trajectory, or the full renormalized interacting mass coordinate. The explicit execution boundary and unchanged B08 status are appropriate. **No further mathematical correction is required within this stated scope.**

[condition]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9ce2bb410e7e9a41022872c9344317e1a4b7bab2/n1/research/team_20261124/b08/README.md
[ward]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/43e9be571916c970549ea327bff3f362dd98b2b1/n1/research/wilson_compact_ward_root/README.md
[gap]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/666f5a0dbfa2b79e97d8958f76fa791bce7504b5/n1/research/critical_closure_20261125/gap/all_compact_cell_gap.md
