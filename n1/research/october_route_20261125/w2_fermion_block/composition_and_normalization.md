# Exact substep composition with the original physical normalization

Task: W2, Issue #116. Human operator: Li Botao. Author: ChatGPT,
GPT-6 Astra Pro, coordinating agent `/root`. This is a written finite-dimensional
proof, not a Lean proof. All statements keep every Majorana and original-source
coordinate. The input pins are canonical
`82be13a88f2fc0b8f30fa39f2201da0fc538b63f`, recovery PR #124
`17afe8b9a789252b287ff4faab11af546ad16052`, and audit PR #111
`0d6283ea26755b4393ee75194c68b03fc33a6427`.

## 1. Sources and the normalization mismatch

Use the original notation and oriented measure of
[`exact_blocking.md`, sections 1, 3 and 5](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/82be13a88f2fc0b8f30fa39f2201da0fc538b63f/n1/research/stage30_20261124/wilson/exact_blocking.md).
Its physical ratio-three kernel is

\[
 K(\chi,\lambda;U)=3^{-6V_c}
 \exp\!\left[-\frac32
 \left(\chi-\frac{Q\lambda}{\sqrt3}\right)^T
 C\left(\chi-\frac{Q\lambda}{\sqrt3}\right)\right].                 \tag{1}
\]

The dimensionless fermion has the original physical dilation. No different
fermion normalization is adopted in this packet. With any real spin-trivial
`Q`, its fluctuation and output matrices are

\[
 L=D+Q^TQ,\qquad D'=3-3QL^{-1}Q^T.                              \tag{2}
\]

Invertibility is required only for the displayed Schur expression, not for
the normalized kernel or its composition.

The recovery note
[`15_majorana_block.md`, section 6](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/17afe8b9a789252b287ff4faab11af546ad16052/n1/research/october_recovery_20261125/15_majorana_block.md)
instead explicitly writes the unrescaled kernel

\[
 b^{-6V_c}\exp[-b(\chi-Q\lambda)^TC(\chi-Q\lambda)/2].           \tag{3}
\]

Its formula `D'=b-b^2 Q(D+bQ^TQ)^{-1}Q^T` is correct for (3).
It is not yet the physical output in (1). At `b=1`, replace the note's
coarse variable by `sqrt(3)` times the physical coarse variable. The
Berezin measure changes by `3^{-6V_c}`, and the exponent becomes precisely
that of (1). The quadratic output is multiplied by three, and each linear
retained-source coefficient by `sqrt(3)`. This recovers the existing
normalization rather than changing it.

For a transported constant mode the two mass maps are, respectively,

\[
 b-\frac{b^2}{m+b}=\frac{bm}{m+b},\qquad
 3-\frac3{m+1}=\frac{3m}{m+1}.                                 \tag{4}
\]

The `3^j` linear mass scaling requested by W4 cannot follow from (3)
without this explicit physical rescaling. Normalization of the Berezin
integral alone does not identify the two retained-field/source conventions.

## 2. The averaged block has a matrix contact covariance

Let `Q_1,...,Q_j` be the actual successive centered ratio-three averages
at the same fixed original gauge field. Their row spaces and column spaces
are the successive complete site-color-spin spaces. All transports include
the thermal seam. Write `Q_b=Q_j ... Q_1`, `b=3^j`, exactly as the canonical
composition theorem does for its forest block.

For each raw centered average, the empty path at the center has coefficient
`1/9`. The other terms are in different fine columns. Hence

\[
 \frac1{81}I\le Q_rQ_r^T\le I.                                \tag{5}
\]

The upper bound is the already proved averaging contraction. No path
cancellation can remove the positive center-column contribution in the
lower bound. On real compact configurations all these matrices are real
and commute with every spin matrix, including `C` and `gamma_5`.

For raw `Q`, the contact coefficient `c_b` of canonical equation (9) becomes
a site-color matrix, tensored with the spin identity. Its exact meaning is
the following finite sum on the final retained space:

\[
 c_{3^j}(U)=\sum_{r=0}^{j-1}3^{-(r+1)}
 Q_j\cdots Q_{j-r+1}Q_{j-r+1}^T\cdots Q_j^T,                    \tag{6}
\]

where the `r=0` term is `I/3`. Equivalently, with the identity on the
appropriate successive space,

\[
 c_1=0,\qquad
 c_{3^{j+1}}=\frac13I+\frac13Q_{j+1}c_{3^j}Q_{j+1}^T.          \tag{7}
\]

Thus one must not insert a raw non-coisometric `Q` into the old scalar
formula without paying this matrix contact term.

### Complete polynomial proof of composition

For a real positive definite spin-trivial contact matrix `c`, the normalized
Gaussian with mean `s` is

\[
 \frac{\operatorname{Pf}(C)}{\operatorname{Pf}(Cc^{-1})}
 \exp[-(\chi-s)^TCc^{-1}(\chi-s)/2].                            \tag{8}
\]

Its complete left-source transform is

\[
 \int d_C\chi\,(8)\,e^{\eta^T\chi}
 =\exp[\eta^Ts-\eta^TcC^{-1}\eta/2].                           \tag{9}
\]

This is the finite skew-Gaussian identity with the same left-source sign
as canonical equation (6). It is an identity in every coefficient of
`eta` and the original external Grassmann algebra. After one further
kernel (1), apply (9) first in its output variable, then in its input:

\[
 \begin{aligned}
 &e^{-\eta^TC^{-1}\eta/6}
 \exp\!\left[
 \eta^T\frac{Q_{j+1}}{\sqrt3}\,3^{-j/2}Q_{3^j}\lambda
 -\frac16\eta^TQ_{j+1}c_{3^j}C^{-1}Q_{j+1}^T\eta\right]\\
 &\quad=\exp\!\left[
 \eta^T3^{-(j+1)/2}Q_{3^{j+1}}\lambda
 -\frac12\eta^T
 \left(\frac13I+\frac13Q_{j+1}c_{3^j}Q_{j+1}^T\right)
 C^{-1}\eta\right].                                         \tag{10}
 \end{aligned}
\]

Commutation of `Q` with `C` gives the displayed ordering. Equality of
every source coefficient uniquely determines the kernel polynomial.
Equations (6)--(10) therefore prove the complete composed kernel:

\[
 K_{3^j}(\chi,\lambda;U)=
 \frac{\operatorname{Pf}(C)}{\operatorname{Pf}(Cc_{3^j}^{-1})}
 \exp\!\left[-\frac12
 \left(\chi-3^{-j/2}Q_{3^j}\lambda\right)^T
 Cc_{3^j}^{-1}
 \left(\chi-3^{-j/2}Q_{3^j}\lambda\right)\right].               \tag{11}
\]

There is no physical `D^{-1}` in this argument. Multiply the identity
by any original polynomial, any interacting fine density, and any gauge
spectator before integration. Every original source, contact and saturated
coefficient is retained, including at a zero of a physical Pfaffian.

### Uniform contact bounds and exact scalar factor

Starting from `c_3=I/3`, (5) and (7) give by induction

\[
 \frac{81}{242}(1-243^{-j})I
 \le c_{3^j}(U)
 \le\frac{1-3^{-j}}2I,\qquad j\ge1.                           \tag{12}
\]

Indeed the lower bound is
`(1/3) sum_{r=0}^{j-1} 243^{-r}` and the upper bound is
`(1/3) sum_{r=0}^{j-1} 3^{-r}`. In particular

\[
 \frac13I\le c_{3^j}(U)\le\frac12I,\qquad
 2I\le c_{3^j}(U)^{-1}\le3I.                                 \tag{13}
\]

Every term in (6) is supported within one final centered cell; different
final cells have disjoint support. The positive scalar in (11) is exactly

\[
 \frac{\operatorname{Pf}(C)}{\operatorname{Pf}(Cc_{3^j}^{-1})}
 =\det(c_{3^j})^{1/2}
 =\prod_{X\in\Lambda_j}\det(c_{3^j,\mathrm{color}}(X))^2.       \tag{14}
\]

To check its sign, diagonalize the real positive color matrix. Its tensor
product with the four-dimensional spin identity commutes with `C`; the
Pfaffian congruence formula and continuity from `c=I` give the positive
square root in (14). This scalar is retained, even though it is extensive:

\[
 3^{-6V_j}\le\det(c_{3^j})^{1/2}\le2^{-6V_j}.                  \tag{15}
\]

These bounds concern the auxiliary normalized kernel. They are not bounds
on the physical partition or its original-source ratios.

## 3. Polar coisometry restores the inherited scalar contact formula

The centered polar block proved in PR #111 is real, spin-trivial,
cell-local, covariant under the fixed thermal group, and coisometric.
For that choice each `Q_rQ_r^T=I`, the product `Q_b` is coisometric,
and every product in (6) equals the final identity. In this case write
`c_b` for the scalar coefficient as in the canonical source. Therefore

\[
 c_b=\frac{1-b^{-1}}2,\qquad
 K_b=c_b^{6V_b}
 \exp[-(\chi_b-b^{-1/2}Q_b\lambda)^TC
 (\chi_b-b^{-1/2}Q_b\lambda)/(2c_b)].                           \tag{16}
\]

This is an application of the existing canonical equations (9)--(10),
not a new scalar composition theorem. The new applicability check is that
the centered polar block supplies those algebraic hypotheses on every
compact field while retaining the thermal covariance of the centered
average. Its retained source dictionary differs from the old forest one.

The exact axial/contact calculation in canonical section 6 now applies
with the same `c_b`, since it uses precisely coisometry and commutation
with `gamma_5`. It transports the original Wilson breaking and every
spectator contact; it does not turn that breaking into a conserved current.

## 4. Why unrescaled repeated kernels do not have these constants

For the literal unrescaled kernel (3) with fixed `b>0` and coisometric
successive `Q`, the contact covariance after `j` substeps is `(j/b)I`.
On an invertible physical input its Schur identity is

\[
 D_j^{-1}=\frac jbI+Q_j\cdots Q_1D_0^{-1}Q_1^T\cdots Q_j^T.     \tag{17}
\]

If `Re D_0>0`, then
`Re D_0^{-1}=D_0^{-*}(Re D_0)D_0^{-1}>0`. Consequently
`||D_j|| <= b/j`. For any unit vector in the nontrivial kernel of the
next block map,

\[
 \operatorname{Re}\langle\psi,(D_j+bQ_{j+1}^TQ_{j+1})\psi\rangle
 =\operatorname{Re}\langle\psi,D_j\psi\rangle\le b/j.           \tag{18}
\]

Thus a positive lower gap independent of `j` cannot follow for that
unrescaled scheme. Equation (18) already applies to flat, positive-mass
Wilson inputs, with every original spin and color retained. The physical
normalization (1) has bounded contact covariance (13) instead.

Bounded contact covariance alone still does not prove a repeated physical
fluctuation gap. The exact thermal flat-background mass witness and the
effective-operator locality invariant are treated in the companion block
proof. C14--C18 and B08/B09 remain subject to their unchanged full criteria.
