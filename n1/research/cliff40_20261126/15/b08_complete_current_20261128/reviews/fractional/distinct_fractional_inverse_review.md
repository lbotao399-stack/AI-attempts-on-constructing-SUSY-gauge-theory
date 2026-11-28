# Distinct review of the complete fractional inverse density and source estimate

28 November 2026. Human operator: Li Botao. Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/full_differential_4050`. Author: ChatGPT, GPT-6 Astra Pro, `/root/actual_admissibility_4050`, with the coordinating contributions attributed to `/root` in the author packet. Task `cliff40-15`, Issue 149.

Input commit `a539cdbd386742764ec36ba1e963eb8bededdca7`; complete tree `b35ef6f10718326a06236506beaf14146032525e`. This is a separate internal AI review, not a formal proof-assistant certificate or a human review. The reviewer did not author the theorem. During review, the reviewer requested a precise coefficient-function scope sentence and an explicit complete four-row norm argument; both appear in the frozen proof.

## Decision and exact object reviewed

**Accepted within the stated coefficient-function scope.** The scalar inverse-power theorem, its complete polynomial extension, and the canonical density/original linear-source corollary follow from the given complete Wilson eigenvalue estimates and the original coherent source formula. All representations, tensor multiplicities, spatial plaquettes, canonical occupations and original four spinor outputs remain.

The frozen proof is `fractional_inverse_spatial_density.md`, 22436 bytes, SHA256 `b1871ac16f38949eb5723f417b78c156ea87cbff859642044b913c1fd8b0e1c7`, Git blob `938dab3fe4574e3520a587160621ff5aa5eeb33b`.

The frozen verifier is `verify_fractional_inverse_spatial_density.py`, 7399 bytes, SHA256 `39429f96dabd6d53565e1c72431b8cc932d26b3ee2d1d7365ef082db8b4cb58b`, Git blob `0540487007e7d089888ee34a44bfe7cd8a2f6b67`.

The reviewer independently matched all five pinned source files against the complete input tree, checked every file bound by the author receipt, and replayed the four author check groups once. The replayed JSON equals the author's JSON exactly. The separate reviewer program has three finite review groups; these are not additional primary scientific groups.

## 1. Original convolution and exact scale comparison

The source normalization has exactly \(3N^3\) spatial links and \(3N^3\) spatial plaquettes. The eigenvalues in the proof give

\[
\frac{\lambda_n(\beta)}{\lambda_0(\beta)}
=\frac{I_{n+1}(\beta)}{I_1(\beta)},
\qquad 0<\lambda_0(\beta)<1.
\]

The normalized convolution is a positive injective contraction on the entire Haar space. The adjacent-ratio bounds in the pinned Wilson-link source have the directions required for both inequalities in equation (5). Their products therefore give the exact sums of inverse hyperbolic sines for every highest weight.

For \(\eta\ge1\), increasing concavity of the inverse hyperbolic sine yields

\[
\operatorname{arsinh}\frac{k+1}{\beta}
\le2\operatorname{arsinh}\frac{k}{\beta}
\le2\eta\operatorname{arsinh}\frac{k}{\eta\beta}.
\]

For \(0<\eta\le1\), the adjacent ratio is the mean of the integration variable under the original positive exponential density; its derivative is its variance. Consequently its negative logarithm decreases with the coupling parameter. The factor \(2\max\{1,\eta\}\) in equation (6) is valid in both cases. No comparison with a different gauge kernel is needed.

## 2. All tensor channels and the product-group issue

Each link is incident to exactly four spatial plaquettes. In a complete tensor product of four highest-weight representations every channel has highest weight at most the sum of the four labels; dual orientations have the same labels. With \(n_{\max}>0\), the inequalities used in the proof are

\[
\begin{aligned}
&4n_{\max}\operatorname{arsinh}
 \frac{4n_{\max}+1}{\beta}
\le40n_{\max}\operatorname{arsinh}
 \frac{n_{\max}}{2\beta},\\
&\sum_{k=1}^{n_{\max}}\operatorname{arsinh}\frac{k}{\beta}
\ge\frac{n_{\max}}2\operatorname{arsinh}
 \frac{n_{\max}}{2\beta}.
\end{aligned}
\]

These prove the complete four-factor price 80; the corresponding five-factor price is 120. The zero-label case is exactly zero. The reviewer independently enumerated all four- and five-factor tensor products with labels from zero through four, retaining their entire multiplicity tables. In all 3750 cases, the maximum label equals the sum of the input labels, and the full dimension with multiplicities equals the tensor-product dimension. These finite checks support the general representation argument; they do not replace its unbounded-label proof.

The plaquette character contributes exactly \((n+1)^4\) cyclic matrix-coefficient products. Its character coefficient contributes one more factor \(n+1\). The fifth power in equation (11) is therefore required and retained. Applying the inverse convolution to each full tensor representation costs the largest inverse eigenvalue among all its channels; unitary coefficient-vector norms justify that bound without deleting any channel.

The rejection of product-group positive definiteness is necessary. The review program tests the complete fundamental matrices \(-i\sigma_1,-i\sigma_2,-i\sigma_3,I\). With the ordered plaquette product, the trace is 2, whereas inversion of all four independent link inputs gives trace −2. A positive Wilson plaquette function on this product group is consequently not invariant under group inversion and cannot be a real positive-definite function there. This auxiliary function test excludes the shortcut; it makes no assertion of a physical field-configuration obstruction.

## 3. Fractional exponents, complete tail and domain

Counting all four links of every plaquette gives 320 in equation (9). The exact scalar exponent allocation is

\[
320\cdot\frac1{1280\max\{1,\eta\}}
\cdot2\max\{1,\eta\}=\frac12.
\]

For the polynomial extension, the five-factor price gives 480 per plaquette and 360 per \(N^3\) times the polynomial degree logarithm. Its allocation is

\[
480\cdot\frac1{1920\max\{1,\eta\}}
\cdot2\max\{1,\eta\}=\frac12.
\]

The full representation tail has no omitted remainder. For \(n>\eta\beta\),

\[
\frac{n(n+1)}{4(\eta\beta+n)}>\frac{n+1}{8},
\qquad e^{1/8}\ge\frac98,
\]

and hence the displayed tail is bounded by

\[
120\sum_{n=0}^{\infty}\binom{n+5}{5}(8/9)^n
=120\cdot9^6=63772920.
\]

The range \(n\le\eta\beta\) has at most \(1+\eta\beta\) terms, each bounded by \((1+\eta\beta)^5\). These prove the entire scalar bound. Absolute summability in the graph norm, together with convergence of the original character expansion, puts the exact full density in the closed inverse-power domain. For operator-valued coefficients, the finite full Fock dimension also permits entrywise closed spectral calculus; convergence in the displayed coefficient norm implies convergence in the full finite-dimensional coefficient space. No representation cutoff is part of the theorem.

The unnormalized inverse convolution retains the explicit factor \(\lambda_0(\beta)^{-3\epsilon N^3}\). On the fixed positive \(K_0\) running family, the logarithm in equation (15), divided by \(N^3\log N\), has the stated zero limit. This limit belongs to the upper-bound expression, not to a physical current lower bound.

## 4. Complete canonical density and original linear sources

In the original coherent formula the coherent states contain \(\sqrt{2\kappa}\psi\) and \(\sqrt{2\kappa}\bar\psi\). Making these the new complete variables yields the Berezin Jacobian \((2\kappa)^q\); it cancels the canonical prefactor \((2\kappa)^{-q}\). Both quadratic matrices are divided by \(2\kappa\). Thus equation (21) has the original canonical normalization and preserves the coherent grading.

There are exactly \(q=6N^3\) complex modes. On the entire signed mass cap, the complete coefficient sums obey

\[
\begin{aligned}
&|m+4|+6\cdot3\cdot\tfrac12<14,\\
&6\cdot3\cdot\tfrac12=9,\\
&14q+\frac{9q}{2}+\frac{9q}{2}=23q.
\end{aligned}
\]

The three original matrices \(\epsilon\sigma_i\) have one unit-modulus entry in every row. Both pairing terms and every directed hopping/color coefficient are included. The finite Grassmann coefficient norm is submultiplicative with the complete signs retained before absolute values are taken for the bound. Its exponential therefore costs at most \(e^{23q}\). The full coherent outer product costs \(4^q\), including the empty and fully occupied entries. Taking the complete Berezin coefficient cannot increase this coefficient sum, so

\[
4^q e^{23q}\le e^{25q}=e^{150N^3}.
\]

For a given link, its two sites contain 24 original Grassmann positions in total. Every link occurrence in the quadratic exponent uses two of these positions. A nonzero monomial can therefore contain at most 12 such occurrences. Each adjoint coefficient has highest weight 2, giving the complete per-link bound 24. Other terms in the full exponential only consume additional Grassmann positions and cannot increase this bound. The coherent outer product has no link dependence.

Complete irreducible decomposition does not introduce an unpriced coefficient factor: for each original coefficient, the sum of products of the two decomposed vector norms is bounded by their original norm product through Cauchy–Schwarz. This includes every multiplicity. It supplies the expansion required in equation (16).

The original ordered source map gives \(cF_m^{\rm can}\) and \(F_m^{\rm can}c^\dagger\) for the respective canonical rows. Each complete creation or annihilation operator has norm one. The same gauge coefficient expansion can be used for all four rows; coefficientwise the four-row column norm is bounded by twice the original coefficient norm. This proves the explicit factor 2, with all four rows retained. Any later spatial/color sum or clover multiplier needs its own coefficients, exactly as the proof states.

The remaining degree logarithm is

\[
\sum_{k=1}^{24}\frac{k+1}{\beta}
=\frac{24\cdot27}{2\beta}
=\frac{324}{\beta},
\qquad 360\cdot324=116640.
\]

These validate equations (27)–(28). The corollary concerns the full canonical density and original linear source rows. It does not automatically price every current mark, clover factor or differentiated source; those require the complete polynomial expansion demanded by equation (19).

## 5. Physical-space and operator scope

Every central one-link convolution commutes with the independent gauge actions at its endpoints, hence so do its spectral powers on their domains. The scalar density and the full canonical coefficient respect the original gauge covariance. An isolated colored row retains its open color transformation law; only its complete original invariant contraction is asserted to preserve the physical space.

The theorem bounds the coefficient function

\[
\left(K/\lambda_0(\beta)^{3N^3}\right)^{-\epsilon}(v^\eta f).
\]

It does not bound the composition of the inverse convolution with multiplication by \(v^\eta f\) on arbitrary gauge-dependent input vectors. The final section 7 explicitly states this distinction. Additional dependence of a proposed input vector must be included in the declared coefficient expansion and its full cost. No thermal lower anchor follows from a coefficient upper bound alone.

No physical numerator sign, common-zero exclusion, admissible tuned mass, complete physical \(N=36\) integral, or B08.3 completion has been proved by this packet. No score increment is approved by this review.

## 6. Verification and preserved corrections

The final author verifier completed with exit 0 and all four declared groups passing; all five source hashes and their complete-tree bindings passed. The reviewer program independently checks three groups: full fusion multiplicities plus the product-group negative control; complete spatial incidence plus exponent/tail arithmetic; complete canonical coefficient/degree budgets. Its finite scope is explicitly separate from the analytic arbitrary-volume proof. The full spatial incidence check at \(N=36\) includes 139968 links and 139968 plaquettes, with four incidences per link.

The two review clarifications were completed before the frozen proof: the overbroad arbitrary-vector action sentence was removed, and the four-row factor 2 was justified coefficientwise. There was no failure of the frozen verifier or of the review program. The reviewer has not changed author files, canonical criteria, accepted scores, or external records.

The adjacent receipt binds the final proof, verifier, source registry, author receipt, replay, complete-tree checks and the independent review fixtures. Four author groups remain four primary groups; source checks and reviewer work are not added again.
