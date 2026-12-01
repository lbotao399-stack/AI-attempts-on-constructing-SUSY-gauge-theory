# Native Wilson–Majorana finite RG: coincident supercurrent and stress sources

Use the original ordered adjoint Wilson–Majorana Grassmann
generators, not a Dirac double, occupied chiral projector, or
division by a gauge-field Pfaffian. These are exact finite algebraic
identities on fixed compact gauge backgrounds; integrating the
original gauge weights preserves the undivided polynomial
identities. They make no analytical statement about the chosen
continuum stress representative, gauge integration, or source scaling.

## Local sources at any common support

Write the Majorana action and its even stress deformation in the
tested exponential convention as
\[
 G(h;U)+\tfrac12\lambda^TK(h;U)\lambda,\qquad
 K(h;U)=C D_W(h;U),\quad K^T=-K,\quad K(0;U)=CD_W(U).
\]
Here \(h\) is a commuting source. For a stress insertion already
defined as an observable \(T_b(U,\lambda)=g_b(U)+
\tfrac12\lambda^T M_b(U)\lambda\), use \(G(h)=G(0)+hg_b\),
\(K(h)=K(0)+hM_b\). If the chosen stress convention is a second or
mixed variation of a metric-dependent kernel, keep the corresponding
higher derivatives of \(G,K\) as additional seagulls; they cannot be
identified with the product of two first derivatives without saying
which generator is meant.

At fixed U the complete gluino–clover supercurrent is linear in the
original Majorana variables, whether at one site or with its
point split restored. Encode its odd sources with independent
external Grassmann variables \(\zeta_a\), writing
\(\eta(h)=\sum_a\zeta_a J_a(h;U)^T\), so that
\(\eta(h)^T\lambda\) is in external-then-internal order. If the
geometric convention makes the source row \(J_a\) itself depend on
\(h\) (the clover, spin frame, or parallel transport), differentiate
that actual row; do not freeze a metric-dependent source. The
source coefficient identities have no disjoint-support hypothesis.
A genuinely higher-degree insertion can instead be represented by
the corresponding ordered Grassmann derivatives, not replaced by a
linear mark.

## Native blocked generator and all contact terms

After one chosen slow/fast split \(\lambda=(x,y)\), write
\[
 K=\begin{pmatrix}A&B\\-B^T&D\end{pmatrix},\qquad
 R=D^{-1},\quad S=A+BRB^T,\quad
 \theta=\eta_x+B R^T\eta_y,\quad
 F=\tfrac12\eta_y^T R\eta_y .
\]
Here \(\theta^Tx=\eta_x^Tx+\eta_y^TRB^Tx\); this formula uses
\(R^T=-R\) and specifies the signs independently of vector notation.
With the declared Berezin order, the exact fast integral in the
invertible chart is
\[
 \mathcal B(h,\zeta;x)=
 e^{G}\operatorname{Pf}(D)\,
 \exp\{\tfrac12 x^TSx+\theta^Tx+F\}.
\]
Proof: \(y=z+RB^Tx\) is an oriented unit triangular change
and cancels the mixed quadratic entry. Integrating the remaining
fast Gaussian produces its oriented Pfaffian and the pure
fast-source contact \(F\). The polynomial coefficient form of
this statement on all fast charts is the direct complementary
Pfaffian formula. The displayed inverse is not part of an estimate:
the undivided coefficients of the original integral extend through
every singular \(D\). At a singular fast chart continue the
*coefficient*, not an individual logarithmic derivative or
Pfaffian-divided factor.

At \(h=0\), write a dot for the *same* original stress derivative.
On the invertible chart the full one-stress insertion into the
blocked source generator is multiplication by
\[
 \dot G+\tfrac12\operatorname{tr}(R\dot D)
 +\tfrac12 x^T\dot S x+\dot\theta^T x+\dot F,\qquad
 \dot R=-R\dot D R,
\]
where
\[
\begin{aligned}
 \dot S&=\dot A+\dot B R B^T+B R\dot B^T-BR\dot D R B^T,\\
 \dot\theta^Tx&=\dot\eta_x^T x+\dot\eta_y^T RB^Tx+
      \eta_y^T(-R\dot D RB^T+R\dot B^T)x,\\
 \dot F&=\tfrac12\bigl(\dot\eta_y^TR\eta_y+\eta_y^TR\dot\eta_y
                  -\eta_y^TR\dot D R\eta_y\bigr).
\end{aligned}
\]
In particular the coincident stress–two-supercurrent coefficient
contains both the fast contraction \(J_{a,y} R J_{b,y}^T\) and its
stress derivative. The latter contains
\(-J_{a,y}R\dot D R J_{b,y}^T\), even if the two source rows are
stress-independent. These are separate from the
\(\tfrac12\operatorname{tr}(R\dot D)\) vacuum response and the transported
linear mark. Multiplying only canonical slow currents in the
blocked action loses these terms. They are not forced to vanish
when the two supercurrents and the stress use the same bond.
For two distinct stress deformations \(h,k\), the logarithmic
Pfaffian contribution is
\[
 \partial_h\partial_k\log\operatorname{Pf}D
 =\tfrac12\operatorname{tr}
      [R D_{hk}-R D_k R D_h].
\]
The first term is the actual second-variation seagull; the second
exists even for affine stress sources. An undivided two-stress
coefficient also includes the product of the first derivatives.
These formulas state local normalizations and source contacts, not
a connected-state subtraction prescription.

## Exact 24-generator native footprint

The companion constructs \(C=\gamma_0\gamma_2\) in its given
Euclidean Clifford representation, with \(C^T=-C\) and
\(C\gamma_\mu=-\gamma_\mu^TC\). It keeps both original directed
Wilson hopping halves on one adjoint link, three physical colors
and four spin components at each of its endpoints. A rational
\(SU(2)\) link and its exact oriented adjoint rotation provide the
bond. Current rows share the same color and bond support, using a
nontrivial clover leaf, inverse transported color, and a forward
Wilson projector in one point-split row. This is a local Wilson
kernel/source footprint and a marked hopping/diagonal stress
direction, not a claim that the fixture is itself the full
periodic lattice or a uniquely normalized continuum stress.
The scalar gauge component is also tested from the clover face's
\(q\).

The direct route forms complementary Pfaffians of the full native
24-generator kernel at twelve distinct rational stress values. An
independent route blocks exactly one site's twelve Majorana
generators and checks its oriented Schur/source/current contacts.
Interpolation of the full quadratic-source coefficient has
degree at most 11 and its polynomial agrees with the independently
blocked expression symbolically. A separate singular-fast value is
checked against the undivided direct source. The first stress
derivative is \(-478515625\,i/5537792\) in the chosen external
spin ordering; dropping the pure fast current contact changes
it by \(-68359375\,i/173056\). The scalar gauge response contributes
\(48828125\,i/35995648\) in the same convention. These numbers are
scope checks, not gauges averaged over a physical ensemble.
The exact formulas above hold for the complete linear combination of
supercurrent rows, without projecting to the particular test spin
components.

## Composition and the finite settlement condition

Sequential blocking on two even fast blocks is exactly compatible
with the joint blocking identity because the Berezin integral in
the original oriented coefficient algebra is linear and their
top-degree volume forms commute. Stress and ordered external-source
coefficient extraction commute with these integrals. Thus repeated
finite RG does not create a license to delete intermediate pure-fast
contacts, nor does it require both intermediate skew blocks to be
invertible. In charts where the inverses exist the equality can
also be proved by composing the triangular shifts; on singular
charts the same equality is literal polynomial Fubini, not a
uniform bound on a rational Schur expression.

For a native source settlement at one block the minimum datum is the
**entire oriented blocked polynomial** in the slow and external
variables (or its prescribed fixed-degree truncation with explicit
stress order). Equating only the no-source map and the transported
linear rows does not identify the marked current/stress hierarchy:
in the checked footprint the omitted source-only monomial already
changes a first stress derivative at two coincident odd sources.
This offers a finite algebraic regression test inside any analytic
block comparison, while leaving the continuum contacts, signed
denominator, and normalization to that comparison.
