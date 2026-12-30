# A curvature-controlled square-scale gap for the original nested Wilson block

Human operator: Li Botao. Derivation: OpenAI ChatGPT GPT-6 Astra Pro
`/root`. This is a bounded C14/C17 and E07 supplier for the original
Wilson–Majorana hard Haar block of PR #293, related to Issue #16. The
research input is `959d2f934e23b7d6f068c6b246a52325e4cc9261`; current main
instructions were checked at `496b64b7c802cf87e13431a8b22630ea45a352a2`.
The companion [all-field obstruction](coherent_gap_sharpness.md) explains
why a hypothesis on the field is needed. Neither result awards a score.

## Exact operator and hypothesis

Use precisely the notation, normalization and compact gauge field of
[the nested source relay](README.md), Sections 1–2. In particular,
`b=3^j` divides every period, the cell is `bX+{0,...,b-1}^4`, `Q_b`
is the actual composed corner-forest coisometry, and

\[
 L_b=D_W(m)+\frac{2}{b-1}Q_b^\sharp Q_b,\qquad
 \operatorname{Re}D_W(m)
 =mI+\frac12\sum_{\mu=1}^4(T_\mu-I)^\dagger(T_\mu-I).
 \tag{1}
\]

At real compact links `sharp` equals the Hermitian adjoint. The full
four-component spinor and all three adjoint colors remain. The temporal
antiperiodic seam lies on cell faces. Every link in `T_mu`, including
the links crossing cell faces, has the original spin sign.

Assume that every plaquette entirely within one cell obeys the
**adjoint operator norm** bound

\[
 \|I-\operatorname{Ad}(U_p)\|\le\varepsilon,
 \qquad 0\le\varepsilon\le\frac1{18b^2}.
 \tag{2}
\]

Here `epsilon` is a deterministic curvature bound, not a change to the
gauge action or integration domain. Plaquettes meeting different cells
are unrestricted. Center-valued plaquettes satisfy (2); no inference
about their fundamental Wilson energy is made.

For every complete fine spinor the following bounds hold:

\[
 \|\lambda\|^2
 \le 2b^2\sum_\mu\|(T_\mu-I)\lambda\|^2
       +8\|Q_b\lambda\|^2,
 \qquad
 \operatorname{Re}L_b\ge
 \left(m+\frac1{4b^2}\right)I.
 \tag{3}
\]

Consequently, on the original bare cap and the additional mass range

\[
 |m|\le\min\left\{\frac1{2592},\frac1{8b^2}\right\},
 \qquad
 \|L_b^{-1}\|\le8b^2.
 \tag{4}
\]

The first inequality in (3) is stronger than a test on `ker Q_b`: it
controls the mean and every remaining fine direction simultaneously.
The extra mass range is sufficient, not claimed necessary.

## 1. Two exact path comparisons

For this proof only, choose the ordinary lexicographic root frame in
each cell: transport from a site to its root by removing all of one
coordinate, then all of the next, in the same increasing order as the
original single-step forest. This is a unitary change of variables in
the estimate; `Q_b` in (1) is retained exactly.

In that frame an internal edge in direction `mu` differs from the
identity by the holonomy of at most `3(b-1)` elementary plaquettes. To
see the count, insert this one step into the lexicographic word and
commute it past the steps in the other three coordinate directions.
There are at most `b-1` steps in each of those directions. Each
commutation exchanges two sides of one unit plaquette. All intermediate
vertices remain in the same cell. Reversing the path only conjugates or
inverts the plaquette factors and preserves their operator norms.
The product telescoping identity for unitary matrices therefore gives
the edge bound `3(b-1) epsilon`.

The native composed path to a site is also monotone. It has exactly the
same number of steps in each direction as its lexicographic path,
although steps from different ternary scales are interleaved. Sorting
one word into the other exchanges at most

\[
 \sum_{1\le\mu<\nu\le4}x_\mu x_\nu
 \le6(b-1)^2
 \tag{5}
\]

neighboring unequal letters, where `x_mu` is the site's coordinate
relative to the root. Each exchange again inserts a conjugated internal
plaquette. Thus the native and lexicographic transport matrices differ
by at most `6(b-1)^2 epsilon` at every site.

The row coefficient of either averaging map is `b^{-2}` and there are
`b^4` sites in a cell. Cauchy–Schwarz gives the operator comparison

\[
 \|(Q_b-Q_b^{\mathrm{lex}})\lambda\|
 \le6(b-1)^2\varepsilon\|\lambda\|.
 \tag{6}
\]

`Q_b^{lex}` here denotes only the comparison average in this proof, with
the same row normalization. It does not replace the physical average
in the action, source map, outgoing kernel or measure.

## 2. The exact box Poincare constant

The free nearest-neighbor difference form on a path of `b` sites with
open endpoints has eigenvectors
`cos[k pi(x+1/2)/b]`, `k=0,...,b-1`, and eigenvalues

\[
 4\sin^2\left(\frac{k\pi}{2b}\right).
 \tag{7}
\]

Substituting the cosine into `2f(x)-f(x-1)-f(x+1)` gives this expression
at interior sites. The endpoint forms `f(0)-f(1)` and
`f(b-1)-f(b-2)` give the same expression using the reflected values
`f(-1)=f(0)` and `f(b)=f(b-1)`. The four-dimensional box form is the sum
of the four commuting path forms. Its only zero vectors are constants,
and its first positive eigenvalue is the `k=1` value in (7).

Concavity of sine on `[0,pi/2]` gives
`sin(pi/(2b)) >= 1/b`. Therefore, for the lexicographically transported
spinor, its norm after subtraction of its cellwise arithmetic mean is
at most `b/2` times the ordinary internal gradient norm. This statement
is componentwise and thus retains the full spin/color space.

Replace each ordinary gradient by the covariant gradient and the edge
error from Section 1. Each site is the endpoint of at most one forward
internal edge in each of the four directions. The squared norm of all
four error columns is at most

\[
 4\,[3(b-1)\varepsilon]^2\|\lambda\|^2.
 \tag{8}
\]

The ordinary internal gradient norm is consequently at most the full
covariant gradient norm plus `6(b-1) epsilon ||lambda||`. Including
the boundary-crossing differences only increases the latter norm.

The norm of the cellwise constant part equals `||Q_b^{lex} lambda||`.
Combine the mean/mean-zero triangle inequality, (6), and (8):

\[
\begin{aligned}
 \|\lambda\|
 &\le \frac b2
        \left(\sum_\mu\|(T_\mu-I)\lambda\|^2\right)^{1/2}
      +3b(b-1)\varepsilon\|\lambda\|
      +\|Q_b\lambda\|+6(b-1)^2\varepsilon\|\lambda\|,\\
 (1-9b^2\varepsilon)\|\lambda\|
 &\le\frac b2
        \left(\sum_\mu\|(T_\mu-I)\lambda\|^2\right)^{1/2}
      +\|Q_b\lambda\|.
 \tag{9}
\end{aligned}
\]

Under (2) the left coefficient is at least `1/2`. Multiplication by two
and the inequality `(u+v)^2 <= 2u^2+2v^2` give the first part of (3).
Multiplying that part by `1/(4b^2)` yields

\[
 \frac{\|\lambda\|^2}{4b^2}
 \le\frac12\sum_\mu\|(T_\mu-I)\lambda\|^2
        +\frac2{b^2}\|Q_b\lambda\|^2
 \le\frac12\sum_\mu\|(T_\mu-I)\lambda\|^2
        +\frac2{b-1}\|Q_b\lambda\|^2.
 \tag{10}
\]

This is the second part of (3). It proves (4) by
`||L_b lambda|| ||lambda|| >= Re<lambda,L_b lambda>` and finite-dimensional
invertibility. No claim that `L_b` is normal is used.

## 3. Consequences for the existing exact Gaussian, with scope retained

For a real field satisfying (2), the existing complex-chart and weighted
inverse arguments can use `M_b=8b^2` in place of `16b^5`. Keep the source
choices `rho_b=1/(1024 M_b)` and `lambda_b=1/(512 M_b)`. The actual
collapsed pin still has coefficient `2/(b-1)`, path length at most
`8(b-1)` in its matrix entries, and endpoint distance at most `4(b-1)`.
On this chart its two perturbation bounds remain

\[
\begin{aligned}
 \|L_b(z)-L_b(0)\|
 &\le8(e^{2\rho_b}-1)
       +\frac2{b-1}(e^{16(b-1)\rho_b}-1)
 \le96\rho_b,\\
 \|e^{\lambda_b f}L_b(z)e^{-\lambda_b f}-L_b(z)\|
 &\le16(e^{\lambda_b}-1)
       +\frac4{b-1}(e^{4(b-1)\lambda_b}-1)
 \le64\lambda_b.
 \tag{11}
\end{aligned}
\]

For example, every displayed exponential argument is at most one, and
`e^u-1 <= 2u` on `[0,1]`. The first line is bounded by
`32 rho_b+64 rho_b`; the second by `32 lambda_b+32 lambda_b`.
The same estimates hold for the homotopy from the identity. The Neumann
inverse argument gives the inherited off-diagonal bound

\[
 \|\mathbf1_A L_b(z)^{-1}\mathbf1_S\|
 \le 4M_b\exp[-\lambda_b d(A,S)],\qquad M_b=8b^2.
 \tag{12}
\]

As in the source proof, the real fine oriented Pfaffian is positive by
continuity along that homotopy, Majorana skewness and gamma-five
Hermiticity. This is the pinned fine Pfaffian, not the unpinned physical
Pfaffian. Every source term in the source's terminating Gaussian
exponential remains, including its negative contact term, and all
normalizations remain as in (1).

On a specified mass window `-b_0/beta <= m <= 0`, the new sufficient
deterministic condition is `b^2 <= beta/(8b_0)`, together with (2) and the
original mass cap. This replaces the earlier *all-field* condition
`b^5 <= beta/(16b_0)` only **on the stated curvature event**. It supplies
no probability for that event and no physical signed bound for its
complement. In particular, restricting a Haar fiber by a hard curvature
indicator need not preserve its holomorphic parameter dependence;
neither a restricted analytic integration theorem nor a new integrated
source relay is inferred from (11).

## Remaining estimate

The next required result is a complete, same-history gauge–Majorana
estimate for the complement of (2), at the actual negative mass and
physical source normalization, or a valid local replacement paying
that complement. Fundamental Wilson energy, adjoint curvature, a
positive reference density, and the actual signed source functional
cannot be interchanged without those bounds. The proof is deterministic
at the admitted fine fields; C14, C17, B08 and the reviewed score remain
unchanged.

## Immutable source references

- Original operator, boundary convention, Hermitian part and inverse
  argument: [stage30 gap packet, Sections 1–5](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/496b64b7c802cf87e13431a8b22630ea45a352a2/n1/research/stage30_20261124/wilson/fine/gap_and_locality.md).
- Exact sources and physical field normalization: [exact blocking,
  Sections 1–5](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/496b64b7c802cf87e13431a8b22630ea45a352a2/n1/research/stage30_20261124/wilson/exact_blocking.md).
- Actual composed path, collapsed pin and existing all-field window:
  [PR293 relay, Sections 1–3](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/959d2f934e23b7d6f068c6b246a52325e4cc9261/n1/research/november_nested_source_relay_20261202/README.md).
- November donor `SourceRead.TaperHol.test`/`Matches` is the calibration
  interface identified in [one_block.md](one_block.md), Sections A–B;
  its ratio architecture is not an imported Majorana massless estimate.

Separate internal AI review and the exact finite path replay accompany
this packet. Finite enumeration checks the enumerated geometry; the
inequalities above prove the all-size statement. No Lean build, physical
Haar simulation or new milestone acceptance is asserted.
