# The literal composed October fermion kernel, with its complete contact matrix

Task `cliff40-01`, [Issue 135](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/135), parent 116; Wilson–Majorana; frozen gate C15. Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra Pro, `/root/odd_calendar`. Main input `8a3955f7e378c1e7779e4e9123f4a83a8ce63e84`. Date: 25 November 2026. Written analytic proof; no Lean compilation is claimed.

## 1. Choice and exact scope

Retain the route's actual succession of centered ratio-three kernels, evaluated using ordered fine-link products at the fixed original gauge field. Integrate their intermediate fields **as a polynomial kernel before eliminating the original fine field**. This is the same blocking map as ROUTE section 1, with no intermediate inverse required. Its contact is the full positive color matrix of W2, not the direct ratio-L contact.

The new results below are the bare accretivity and original-fine-link complex tube for that literal collapsed kernel, and their calendar admission in the companion note. The existing ratio-three composition theorem is cited and rederived to fix the complete source dictionary. No effective input at a later October step is identified with the bare Wilson operator.

Notation is inherited from [W2 composition][composition] and [PR133 ratio matching][odd]: `Q_r` is the raw centered average at substep r; `Q_L=Q_j ... Q_1`, `L=3^j`; `c_L` is its accumulated matrix contact; `C_f,C_c` are the original charge matrices; `F,eta` are all original fine source rows and their left odd generators; `chi` is the complete retained Majorana field. All twelve spin/color coordinates at every site remain. The suffix products below are interpreted as the identity for an empty suffix.

The same algebraic composition statements hold for any finite chain of odd ratios at least three: replace each displayed ratio-three kernel by its already proved physical ratio at that substep. The quantitative bounds in sections 4–6 are stated for the powers-of-three calendar chosen by the route.

## 2. Exact Gaussian composition and geometry

At one substep, with its own full retained volume, the physical kernel is

\[
 K(\chi,\lambda;U)=3^{-6V_c}
 \exp\!\left[-\frac32(\chi-Q\lambda/\sqrt3)^TC_c
                         (\chi-Q\lambda/\sqrt3)\right].             \tag{1}
\]

Every coarse edge used in a later `Q_r` is expanded into its ordered original fine edges, including the temporal seam signs. Every original fine site has a unique balanced-ternary address in the final cell:

\[
 x-LX=\sum_{r=1}^{j}3^{r-1}z_r,\qquad
 z_r\in\{-1,0,1\}^{4},\qquad
 -\frac{L-1}{2}\le(x-LX)_\mu\le\frac{L-1}{2}.                      \tag{2}
\]

Uniqueness follows successively by reduction modulo three, selecting the representative in `{-1,0,1}`. The interval identity at each step proves that these cells partition every torus whose periods are divisible by L. The final cell is exactly the centered October ratio-L cell.

For a specified endpoint, `Q_L` has weight `L^{-2}` times a convex average of orthogonal path transports. Its paths concatenate j monotone stage paths, with coarse edges expanded to fine edges. They need not be shortest fine paths. Their lengths obey

\[
 \operatorname{length}\le4\sum_{r=1}^{j}3^{r-1}=2(L-1).             \tag{3}
\]

Each stage path stays in the appropriate nested centered cell. All of its fine edges therefore stay in the final cell. Each stage is monotone in each coordinate and visits a fixed unoriented fine edge at most once. Across the whole concatenation a fine edge can occur at most j times. This multiplicity is retained in section 4. For example, the one-dimensional word `0 -> 3 -> 2` traverses the edge from 2 to 3 twice; treating this hierarchy as an all-shortest-path average is invalid.

Disjoint final cells imply that `Q_L Q_L^T` and every suffix covariance in the following contact are diagonal in the final **site** labels; their color matrices need not be scalar. Thus their inverses retain the same finite cell support. In particular, inversion of `c_L` does not introduce spatial tails.

The exact recursion and its solution are

\[
 c_1=0,\qquad
 c_{3^{r+1}}=\frac13 I+\frac13Q_{r+1}c_{3^r}Q_{r+1}^T,
\]
\[
 c_L=\sum_{r=0}^{j-1}3^{-(r+1)}
 Q_j\cdots Q_{j-r+1}Q_{j-r+1}^T\cdots Q_j^T.                     \tag{4}
\]

To verify the normalization and every coefficient, use a full left retained source. A Gaussian with mean s and positive spin-trivial contact c has transform

\[
 \int d_C\chi\,
 \frac{\operatorname{Pf}(C)}{\operatorname{Pf}(Cc^{-1})}
 e^{-(\chi-s)^TCc^{-1}(\chi-s)/2+\eta^T\chi}
 =e^{\eta^Ts-\eta^TcC^{-1}\eta/2}.                              \tag{5}
\]

Applying (5) first to the outer kernel and then to the inner kernel gives mean `Q_{r+1}s/sqrt(3)` and contact `I/3+Q_{r+1}cQ_{r+1}^T/3`. Equality of all retained source coefficients determines the finite kernel polynomial. Consequently

\[
 K_L(\chi,\lambda;U)=
 \frac{\operatorname{Pf}(C_c)}{\operatorname{Pf}(C_cc_L^{-1})}
 \exp\!\left[-\frac12(\chi-L^{-1/2}Q_L\lambda)^T
 C_cc_L^{-1}(\chi-L^{-1/2}Q_L\lambda)\right],
\qquad \int d_{C_c}\chi\,K_L=1.                                \tag{6}
\]

Each raw average is a contraction. The empty central path gives the lower bound for each ratio-three row; W2's recursion yields

\[
 \frac{81}{242}(1-243^{-j})I\le c_L
 \le\frac{1-L^{-1}}2I,
 \qquad \frac13 I\le c_L\le\frac12 I,
 \qquad 2I\le c_L^{-1}\le3I.                                  \tag{7}
\]

The complete scalar in (6) is

\[
 \frac{\operatorname{Pf}(C_c)}{\operatorname{Pf}(C_cc_L^{-1})}
 =\det(c_L)^{1/2}
 =\prod_{X\in\Lambda_c}\det(c_{L,\mathrm{color}}(X))^2>0.         \tag{8}
\]

The equality and its sign follow by the Pfaffian congruence identity, diagonalizing the positive color matrix, and continuity from the identity. It is an extensive scalar and remains in the output.

For arbitrary odd substep ratios `L_1,...,L_j`, (4) is replaced exactly by

\[
 c_{L_1\cdots L_r}
 =L_r^{-1}I+L_r^{-1}Q_r c_{L_1\cdots L_{r-1}}Q_r^T,
\qquad
 Q_{L_1\cdots L_j}=Q_j\cdots Q_1.                              \tag{9}
\]

The weight is `(L_1...L_j)^{-2}` and the physical mean is `(L_1...L_j)^{-1/2} Q_{L_1...L_j}lambda`. Formula (5) proves (6) at every such allowed odd factorization and every compatible finite period.

### Distinction from a direct block

At a flat field, the hierarchical and direct spatial averages coincide, but their contacts already differ:

\[
 c_L^{\mathrm{composed}}=\frac{1-L^{-1}}2I,
 \qquad c_L^{\mathrm{direct}}=\frac1L I.
\]

For L=9 they are `4I/9` and `I/9`. On a transported constant sector the two physical mass maps are respectively

\[
 \frac{Lm}{1+(L-1)m/2},\qquad\frac{Lm}{1+m}.                     \tag{10}
\]

At L=9 and m=1 these give `9/5` and `9/2`. This is also a literal thermal-sector test: choose spatial links equal to the identity and temporal links equal to the identity except `U_seam=i sigma_3`. All plaquettes are the identity, while the seam-decorated adjoint transport is `diag(1,1,-1)`. It has covariantly constant thermal sections in the first two color directions, with all four spinor components retained, as proved in W2 `uniform_block/gap_decay_and_calendar.md`, section 6. The trivial-holonomy thermal field itself has no zero-momentum mode. On curved fields their path averages also differ. The calculation here retains (6), as chosen in ROUTE; it never substitutes the direct block of PR133. Both normalized kernels recover the same original integral after the retained field is integrated, but their retained-source functionals have different dictionaries.

## 3. Complete source pushforward, including the Schur contact

In the following formulas `L_op` means the actual collapsed fine fluctuation operator:

\[
 L_{\rm op}=D_W(m)+L^{-1}Q_L^Tc_L^{-1}Q_L.                       \tag{11}
\]

This explicit definition differs from the direct-block `D_W+Q^TQ` because the kernel has changed back to the route's composed kernel. Charge compatibility holds because `Q_L,c_L` are spin-trivial and `c_L` is symmetric. Expanding (6) and completing the skew Gaussian uses the translation

\[
 \lambda=\lambda'
 +L^{-1/2}L_{\rm op}^{-1}Q_L^Tc_L^{-1}\chi
 -L_{\rm op}^{-1}C_f^{-1}F^T\eta.                              \tag{12}
\]

With the full incoming interaction `W(U,lambda;eta,J)` and all its original sources J, the resulting identity is

\[
\begin{aligned}
 &\int d_{C_f}\lambda\,K_L
  e^{-\lambda^TC_fD_W\lambda/2+\eta^TF\lambda-W(U,\lambda;\eta,J)}\\
 &=\det(c_L)^{1/2}
   \frac{\operatorname{Pf}(C_fL_{\rm op})}{\operatorname{Pf}(C_f)}
 \exp\!\left[-\frac12\chi^TC_c
 \left(c_L^{-1}-L^{-1}c_L^{-1}Q_LL_{\rm op}^{-1}Q_L^Tc_L^{-1}\right)\chi\right.\\
 &\qquad\left.
 +L^{-1/2}\eta^TFL_{\rm op}^{-1}Q_L^Tc_L^{-1}\chi
 -\frac12\eta^TFL_{\rm op}^{-1}C_f^{-1}F^T\eta\right]\\
 &\quad\times\left\langle
 e^{-W\left(U,\lambda'
 +L^{-1/2}L_{\rm op}^{-1}Q_L^Tc_L^{-1}\chi
 -L_{\rm op}^{-1}C_f^{-1}F^T\eta;\eta,J\right)}
 \right\rangle_{L_{\rm op}} .                                 \tag{13}
\end{aligned}
\]

The expectation has exactly the original oriented Gaussian normalization. The negative original-source contact sign follows from placing eta on the left. Every mixed term, scalar, interaction coefficient and saturated source coefficient is retained. Only the inverse of (11) is assumed; no physical `D_W^{-1}` or intermediate `D_r^{-1}` is used.

For any original finite polynomial, the complete retained generating function is obtained by multiplying (13) by `exp(xi^T chi)` and integrating chi. At retained source `xi=0`, (6) and finite-dimensional Fubini give exactly

\[
 \int d_{C_c}\chi\int d_{C_f}\lambda\,K_L
 e^{-\lambda^TC_fD_W\lambda/2+\eta^TF\lambda-W}
 =\int d_{C_f}\lambda\,
 e^{-\lambda^TC_fD_W\lambda/2+\eta^TF\lambda-W}.                 \tag{14}
\]

This is coefficientwise in the complete original source family and remains valid when the original physical Pfaffian vanishes. A compact gauge spectator and the October gauge kernel can be included before integration; its normalized gauge integral preserves the same identity. Setting the retained **field** chi to zero is not the operation in (14).

## 4. A new bare gap for the literal composed kernel

For each final cell, apply the weighted variance identity to all endpoint/path pairs. Their total weight is `L^4`; their weighted mean is `(Q_L psi)(X)/L^2`. Orthogonality gives

\[
 \sum_{x\in B(X)}\|\psi(x)\|^2
 =\|Q_L\psi(X)\|^2
 +\sum_{x,\wp}w_{x,\wp}
   \|W(\wp)\psi(x)-(Q_L\psi)(X)/L^2\|^2 .                     \tag{15}
\]

The sum of the path weights for each endpoint is one. Replacing the weighted mean by the field at the central site only increases the variance. Telescoping each path and using Cauchy–Schwarz gives its length times the sum of its edge differences. Equations (2)–(3), the bound j on the multiplicity of each unoriented edge, and `L^4` endpoints therefore give

\[
 \|\psi\|^2\le\|Q_L\psi\|^2
 +2jL^4(L-1)\sum_{\mu=0}^{3}\|(T_\mu-1)\psi\|^2.              \tag{16}
\]

Distinct final cells have no shared internal edges. The unchanged seam-decorated transports are orthogonal, including reversed edges, so this proof applies at every seam position and to every compact link field. The factor j is a deliberate conservative payment for repeated hierarchical edges.

By (7), the Hermitian part of the **actual** operator (11) obeys

\[
\begin{aligned}
 \operatorname{Re}\langle\psi,L_{\rm op}\psi\rangle
 &=m\|\psi\|^2+\tfrac12\sum_\mu\|(T_\mu-1)\psi\|^2
   +L^{-1}\langle Q_L\psi,c_L^{-1}Q_L\psi\rangle\\
 &\ge\left(m+\frac1{4jL^4(L-1)}\right)\|\psi\|^2.             \tag{17}
\end{aligned}
\]

Here `1/[4jL^4(L-1)] <= 2/L`; multiplying (16) by the former number fits both positive terms. Use the explicit margin

\[
 |m|\le\gamma=\frac1{8jL^4(L-1)}.
 \qquad
 \operatorname{Re}L_{\rm op}\ge\gamma I,
 \quad \|L_{\rm op}^{-1}\|\le\gamma^{-1},
 \quad \|L_{\rm op}\|\le8+|m|+3/L<10.                        \tag{18}
\]

This proves a nonempty bare domain at every allowed ratio in the chosen calendar. It avoids the intermediate-gap assumption: all intermediate integrations have already been performed as the normalized polynomial identity (6). It neither proves positivity of each separately normalized interacting intermediate body nor gives a gap for the generated operator in the next October step. Those are distinct downstream hypotheses.

## 5. A complex tube measured in original fine links

Every coarse transport is first expanded to original fine edges. Suppose each **oriented original fine-link** matrix differs from its compact background by at most epsilon; include the reverse orientation, and preserve the thermal signs. Complexification uses algebraic transpose and reverse transport, not conjugate transpose.

The path length (3) and the normalized endpoint weights imply

\[
 \|Q_L(z)\|\le(1+\epsilon)^{2(L-1)},\qquad
 \|Q_L(z)-Q_L\|\le(1+\epsilon)^{2(L-1)}-1.                     \tag{19}
\]

Every suffix in (4) obeys the same bound (a conservative bound in original fine-link distance). Since the positive coefficients in (4) sum to less than one half,

\[
 \|c_L(z)-c_L\|
 \le\tfrac12\{(1+\epsilon)^{4(L-1)}-1\}.                       \tag{20}
\]

If `4(L-1)epsilon<=1/2`, the binomial/geometric estimate gives

\[
 \|Q_L(z)\|\le2,\quad
 \|Q_L(z)-Q_L\|\le4(L-1)\epsilon,\quad
 \|c_L(z)-c_L\|\le4(L-1)\epsilon.                             \tag{21}
\]

If also `12(L-1)epsilon<=1/2`, the inverse series about the real matrix `c_L` gives

\[
 \|c_L(z)^{-1}\|\le6,
 \qquad
 \|c_L(z)^{-1}-c_L^{-1}\|\le72(L-1)\epsilon.                   \tag{22}
\]

All these inverses stay inside the final site's color block. In the collapsed penalty, split the difference by changing, in order, the left Q, the right Q, and the inverse contact while keeping the other factors as displayed:

\[
\begin{aligned}
 &Q_L(z)^Tc_L(z)^{-1}Q_L(z)-Q_L^Tc_L^{-1}Q_L\\
 &=(Q_L(z)-Q_L)^Tc_L(z)^{-1}Q_L(z)
   +Q_L^Tc_L(z)^{-1}(Q_L(z)-Q_L)\\
 &\qquad+Q_L^T(c_L(z)^{-1}-c_L^{-1})Q_L .
\end{aligned}
\]

The three norm costs are respectively `48(L-1)epsilon`, `24(L-1)epsilon`, and `72(L-1)epsilon`. The physical factor `1/L` in (11) is essential. Including all eight Wilson hops yields

\[
 \|L_{\rm op}(z)-L_{\rm op}\|
 \le\left(8+144\frac{L-1}{L}\right)\epsilon
 \le152\epsilon.                                             \tag{23}
\]

Thus sufficient original-fine-link radii are

\[
 \epsilon\le\gamma/304
 \ \Longrightarrow\
 \|L_{\rm op}(z)^{-1}\|\le2/\gamma,
\]
\[
 \epsilon\le\gamma/608
 \ \Longrightarrow\
 \|L_{\rm op}(z)-L_{\rm op}\|\le\gamma/4.                      \tag{24}
\]

Both imply all smallness conditions used in (21)–(22) by (18), `j>=1`, and `L>=3`. No independent smallness assumption on intermediate coarse links was inserted.

With the same grouped-power notation as PR133, take

\[
 T=1-\frac\gamma{100}L_{\rm op},\qquad
 \rho=1-\frac{\gamma^2}{400}.
\]

The real accretive bound and norm below ten give `||T||^2 <=1-gamma^2/100`; (24) then gives

\[
 \|T(z)\|\le1-\gamma^2/400=\rho<1,
 \qquad L_{\rm op}(z)^{-1}=\frac\gamma{100}\sum_{r=0}^{\infty}T(z)^r.
                                                                    \tag{25}
\]

The penalty in (11) reads only one final cell, including its contact inverse. Hence T has cell propagation one with the full cell as its gauge-dependence collar. This is precisely the locality hypothesis needed by the existing grouped open-word argument; it does not assert spatial locality after conditional gauge integration.

## 6. Complete Gaussian source prices at this contact

The source bracket in the PR133 open-word estimate is replaced by its literal value from (13). With `||Q_L(z)||<=2`, `||c_L(z)^{-1}||<=6`, retained radius h and unchanged original source radii, its bound is

\[
 \frac{72}{L}h^2+
 \frac{12}{\sqrt L}h\sup_a\rho_a+
 \frac12(\sup_a\rho_a)^2.                                    \tag{26}
\]

This is the scalar source bracket, not a bound for the whole coefficient by itself. The inherited complete coefficient bound is the bracket multiplied by `gamma*d_B^2*rho^(ns+ell)/100`, with `d_B=12(2Ls)^4`; the complete rooted far price, including its word count and ordered-derivative factors, is equation (7) of [calendar_admission.md](calendar_admission.md). These are precisely the counts in [PR133 open words, (13), (19)][open]. The original-source quadratic term is unchanged. The local term `-chi^TC_cc_L^{-1}chi/2` and extensive scalar (8) both remain; neither is silently included in a small irrelevant remainder. Original nontrivial F is handled by its full linear substitution and its actual coefficient/support norm. The whole shifted W in (13) is still present.

For ordered Lie increments in the original color normalization, require `sup_e sum_i |z_i| ||ad A_(i,e)||_op <= s_0=gamma/1216`. Here the source color norm has `||ad A||_op=2||A||`; the bound is cumulative over all increments, including both orientations. Then both oriented link errors are at most `exp(s_0)-1<=2s_0=gamma/608`. The native support count, all residues, full matrix coefficients and ordered derivatives of the existing open-word proof therefore carry over with (18), (25), (26), and this `s_0`. Its quantitative entry conditions are paid in [calendar_admission.md](calendar_admission.md). This is a preconditional bare supplier, not the missing actual conditional-measure cumulant theorem.

[composition]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/72cd7b4a952082f23555239bfa7ea9eef3b4bca4/n1/research/october_route_20261125/w2_fermion_block/composition_and_normalization.md
[odd]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/a901387556ac578738baa8c5e0c5360bcc865656/n1/research/october_route_20261125/w5_soul_step/conditional_measure/odd_ratio_and_complex_tube.md

[open]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/a901387556ac578738baa8c5e0c5360bcc865656/n1/research/october_route_20261125/w5_soul_step/conditional_measure/operator/open_covariance_supplier.md
