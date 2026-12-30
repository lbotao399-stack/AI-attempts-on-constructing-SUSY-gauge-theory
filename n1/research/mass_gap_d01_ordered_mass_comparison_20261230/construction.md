# Continuation of the finite lattice observables

Fix one finite lattice in the [statement](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/395c63be0acfd2602b7e79d4fc3d637010c98127/n1/research/lattice_gap_statement_20261229).
Write $\beta$ for its gauge coupling, $b$ for the prescribed
bare mass, and $s$ for the complex interpolation variable.
For **real** $t$ the undivided functional is

$$
 I_t(A)=\int \mathrm{gaugeDensity}(\beta,U)\,
        \mathrm{berezin}(U,tb,A(U))\,d\mathrm{linkMeasure}(U).
$$

The measure contains the original gauge weight once.
The empty word gives $Q(t)=I_t(1)$ and the expectation is
$I_t(A)/Q(t)$ when $Q(t)\ne0$.

## 1. The genuine polynomial

For each fixed good $A$, $I_t(A)$ has a unique complex
polynomial continuation in $t$. Here good means the subspace
used by [`Compact`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/395c63be0acfd2602b7e79d4fc3d637010c98127/n1/research/lattice_gap_dag_20261229/LatticeDag/Compact.lean). The argument has
three finite steps.

1. [`family`](Family.lean) asks for a degree bound independent
   of $U$, allowing coefficients to depend on $U$.
   [`Ordered`](Ordered.lean) proves this for the actual matrix
   entries and alternating sums defining `orderedWord`. It
   includes the empty-size and wrong-parity branches.
   [`Berezin`](Berezin.lean) extends to a fixed polynomial
   insertion and then to every element of the good subspace.
2. If the degree is at most $d$, the Lagrange basis at
   $0,\ldots,d$ reconstructs the integrand at each $U$.
   Integrating this **finite** sum needs integrability at
   just the nodes. [`quadrature`](Sampling.lean) proves the
   equality for every real $t$. This avoids a measurable
   choice of pointwise polynomial coefficients. Equality on
   the real axis also proves uniqueness.
3. [Polynomial insertions](Insertion.lean),
   [the integrated polynomial](Polynomial.lean) and
   [the empty word](Vacuum.lean) give the normalization
   including both endpoints. This construction divides by
   no configuration-dependent determinant. The real
   interpolation identity concerns the undivided functional
   even where a normalized expression would be singular.

The map $A\mapsto P_A$ taking $I_t(A)$ to this polynomial is
[linear](Reading.lean). It has an algebraic linear
[extension](Amplitude.lean) to all observable-valued functions.
All physical insertions lie in the original subspace, so the
value of the extension away from it is irrelevant to their
readings. It is convenient for bounding uncountable
[test classes](positive/proof.md).

## 2. Changing the letters along the path

One need not replace the prescription by a polynomial fit.
Use [`mix n R`](Mix.lean), the algebraic span of
$s\mapsto g(s)A$ with $g$ holomorphic on $|s|<R$ and continuous
on $|s|\le R$, and $A$ fixed and good. This class is closed
under ordered products. Put $P(s)=P_{A(s)}(s)$. By finite
linearity this is regular on the disk and equals
$I_t(A(t))$ on the real axis, by [`amplitude_real`](Amplitude.lean).

For $b\ge0$ and $Rb<1$, $1-sb$ stays in the right half-plane.
[`HalfPower`](HalfPower.lean) handles all integer powers
$(1-sb)^{j/2}$ there, including negative powers, and proves
agreement with $(\sqrt{1-tb})^j$ on the real segment. The
bare admitted masses eventually satisfy the disk condition
at fixed $R$ and period. This fact says nothing about the
growth of the other coefficients.

A [`Path`](Letter.lean) assigns a possibly different analytic
insertion to each marked letter, with the exact ordered,
scalar-subtracted factors at zero and one. Multiply in list
order. Neither the ordering map nor the subtractions are
moved across separate fields. Endpoint interpolation by
itself gives no smallness of the resulting amplitudes.

## 3. The circle inequalities

Define the absolute angular mean and two weighted functions by

$$
 \mu_R(f)=\frac1{2\pi}\int_0^{2\pi}|f(Re^{i\theta})|\,d\theta,
 \qquad V=\chi Q,\qquad
 D=\chi(P-P(0)Q/Q(0)),\qquad V(0)=1.
$$

Assume the same disk regularity on $\chi$. In particular $D(0)=0$.
For any such $f$ and $|w|<R$,

$$
 |f(w)-f(0)|\le\frac{|w|}{R-|w|}\mu_R(f).
$$

Subtract the two Cauchy kernels to get $w/[z(z-w)]$.
On $|z|=R$ use $|z-w|\ge R-|w|$ and cancel $R$ with the
speed of the parametrization. See [the angular integral](Mean.lean),
[the two Cauchy formulas](Cauchy.lean) and
[the difference kernel](Kernel.lean).

* For $R\ge2$ and $4\mu_R(V)\le R$, the inequality gives
  $|V(1)-1|\le1/2$. Therefore $|V(1)|\ge1/2$ and
  $|P(1)/Q(1)-P(0)/Q(0)|\le 4\mu_R(D)/R$.
* For $R=2$ use $\mu_2(V-1)\le1/2$ instead. Apply the
  inequality directly to $V-1$ and $D$. The ratio error
  is at most $2\mu_2(D)$.

These are [`Envelope.step`](Defect.lean) and
[`Short.step`](Short.lean). They control division at the
evaluation point without bounding a reciprocal on the circle.
In [`Payment`](Comparisons.lean) the two alternatives are
scaled to give the same conclusion, an error at most $2\alpha$.
[`finite_comparison`](Factors.lean) expresses it for the
actual ordered words. [`ordered_mass`](Windows.lean)
passes the bound to the quantifiers of
[`MassComparisonO`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/395c63be0acfd2602b7e79d4fc3d637010c98127/n1/research/lattice_gap_dag_20261229/LatticeDag/Ordered/Bridge.lean) as soon as
one such error sequence tends to zero uniformly on each
specified class. The convergence assertion is an input.
