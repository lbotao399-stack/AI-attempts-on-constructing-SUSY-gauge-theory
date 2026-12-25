# Positive physical measures on complete chiral pairs, including the singular strata

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D01.2 and D02.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 25 December 2026 UTC.
Use [transport (4)–(5)](overlap_charged_transport_dec25.md)
at **c7a1f0702eb30b779d918fe5c03cb472d648be97**,
[limits (3)–(4)](overlap_spectrum_limits_dec25.md),
blob **2f19428dc3e6a3ba6589a983ed6b1277fa321221**,
and [square (1)](overlap_division_square_dec24.md),
blob **d9abbdc1ba3f43b8fa719d4d302433128f12b480**.
Use the same massless single Majorana integral
and its original physical coordinates. Fix a period
$d$ and write $a=a_N$. All constants in this note
may depend on $d$.

## 1. The raw positive measures

At each site $o$ and chirality $\sigma$ take the
three first coordinate rows $e$ of the three spin
pairs, one per color, in that Weyl space there.
The second row is $\bar e J_{\rm spin}$. Use the
source-order insertion
$$
  \sigma\,\frac{a^4\|C_{N,0}\|}{h^2}
        \sum_{\substack{e\ \mathrm{at}\ o,\sigma\\
                        \mathrm{color\ lines}}}
                    (eX)(\bar e J_{\rm spin}X) .                    \tag{1}
$$
The norm is on the charged two-dimensional block.
This is exactly the comparison of the two fitted
columns in transport (5), with the complete-line
sign. Center every letter with the original
fine contact at the same links. At this point
include **no** nonlinear preimages or scalar
subtractions. For any list of $b$ signs put a
mass at the tuple of physical positions
$(ao_1,\ldots,ao_b)$ equal to the undivided
ordered product of (1) evaluated between the
two wedges of [words §1](overlap_occupied_words_dec24.md),
integrated with $d\mu$ and divided by $\mathcal Z$.
Denote the resulting measure by $\mu_{N;\sigma_1,\ldots,\sigma_b}$.
Use the same notation with a restriction in parentheses
for a restriction of the original gauge integral.
This is a finite positive measure even at coincident
sites by square (1), which applies separately on
**each draw** and for each choice of color lines.
The color sum is invariant under the real adjoint
action. More generally an absolute estimate on
this measure controls a complex spectator of
modulus at most one before the gauge integration.

For two insertions there are only the following
possibilities by [exterior (1)](overlap_spectrum_exterior_dec25.md).

* For equal signs both plus or both minus there
  must be four zero coordinates on this Weyl space
  and none on the other. The full measure is a
  saturated coefficient in the component of
  [words (5)](overlap_occupied_words_dec24.md)
  with $\nu=4\sigma$.
* For opposite signs and a singular matrix there
  must be two zero coordinates on **each** Weyl
  space. In particular vanishing total index
  alone need not imply invertibility.
* For opposite signs on the invertible set,
  $K=D^{-1}-1$ as in [rows (1)](overlap_spectrum_rows_dec25.md),
  blob **57833aec8ec8d3a8493595afdc023e2ffb623b5b**.
  Let $\mathbf1_{o,\sigma}$ be the coordinate
  projection at this site and chirality. Then
$$
 \begin{split}
   &\mu_{N;\sigma,-\sigma}(p_0>0)\{(ao,ao')\}\\
   &\quad =\frac12\left(\frac{a^4\|C_{N,0}\|}{h^2}\right)^2
        \mathbb E_0
        \|\mathbf1_{o,\sigma} K\mathbf1_{o',-\sigma}\|_{\rm HS}^2 .
                                                                    \tag{2}
 \end{split}
$$
  Indeed for each pair of lines rows (1) gives
  the squared length of the first row of the
  quaternionic two-by-two block. Its second row
  has the same length and $C^{-1}$ is unitary
  within each chiral fiber. This explains the
  factor $1/2$. The expectation uses the original
  law $p_0\,d\mu/\mathcal Z$.

## 2. Cancellation of the prescribed contacts

A partial diagonal means equality of any two
distinct argument positions in the physical
torus. If a smooth joint test $f$ and every
partial derivative through **total order three**
vanish on all such diagonals, the measure of §1
evaluated on $f$ coincides with the renormalized
coefficient $F_N$ on that comparison of columns.

To prove this, each single insertion has zero
linear scalar by charge two modulo four. A term
of the initial nonlinear change of
[collision (6)–(7)](overlap_division_collision_dec24.md)
evaluates two arguments at the same original
site. A subtracted scalar involving at least
two arguments in [scalar (3),(6)](overlap_division_scalar_dec24.md),
blob **ada8435b94c8e452577f8dfbb943ba1707e3d01c**,
evaluates at most three total derivatives on its
arguments on their full diagonal. In expanding
the exponential the label sets of different
factors are disjoint. For a product of such
operations choose one nontrivial factor first.
Its evaluation at its diagonal vanishes
identically in all the other arguments. Later
derivatives in those other arguments still give
zero. This proves the claim on joint tests by the
Fourier extension of limits §5, or by applying
these finite jets directly.

In transport (5) the two numerical reference
vectors are bounded independently of the depth.
Pass to a further common subsequence on which
both converge for every fixed period. Their
limits span the same two-dimensional space:
the inverse of $\|C_{N,0}\| C_{N,0}^{-1}$ has
norm one. Thus limits (3)–(4) apply by
multilinearity and a telescoping difference.
They give one limit on all the joint tests
above. In particular
$$
         \left|\int f\,d\mu_{N;\sigma_1,\ldots,\sigma_b}\right|
                       \le C_{b,d}\|f\|_{C^{10b+2}}.               \tag{3}
$$
Use the same selection for all previous
measurements and for
[the finite-resolution witness](overlap_spectrum_witness_dec25.md).
In the expression for (3) there is no change
of normalization of any of the previous labels.

## 3. Weighted weak limits

Use the smooth nonnegative function of physical
points
$$
       w(x,y)=\left(
           \sum_{\substack{0\le\mu<4\\\mathrm{torus\ axes}}}
             |e^{2\pi\mathrm i x^\mu/d}
                -e^{2\pi\mathrm i y^\mu/d}|^2\right)^2.
$$
It has vanishing derivatives through order three
at $x=y$. For the maximum distance $r(x,y)$ on
the period-$d$ torus, the sine bounds on
$[0,\pi/2]$ give
$$
       (4r(x,y)/d)^4\le w(x,y)\le
                              16(2\pi r(x,y)/d)^4 .
$$
Multiply the positive measure by the product
of $w$ over unordered pairs of its arguments.
The mass is bounded by (3) on that one fixed
trigonometric polynomial. The weighted measures
converge weakly on the compact product torus
by (3) applied to smooth multiples, positivity
and uniform density. Hence the original measures
converge on all continuous tests with compact
support off the partial diagonals. On disjoint
closed sets with separation $\Delta$ the mass
is at most $C_{b,d}(d/(4\Delta))^{2b(b-1)}$.
For any **countable** additional list of measurable
restrictions on the gauge integrals, take a further
common subsequence for the weighted measures on
each restriction. They are dominated by the
unrestricted ones even if a restriction depends
on the cutoff. This includes separate limits on
the three types in §1. A finite partition continues
to sum to the original limit.

For real smooth scalar multipliers $f,g$ on the
torus the matrix commutator $[f,K]=fK-Kf$
has kernel $(f(x)-f(y))K(x,y)$. Thus (2) and
(3) imply
$$
 \boxed{\displaystyle
 \left(\frac{a^4\|C_{N,0}\|}{h^2}\right)^2
     \mathbb E_0\|[f,[g,K]]\|_{\rm HS}^2
               \le C_d\,\operatorname{Lip}(f)^2
                              \operatorname{Lip}(g)^2 .}            \tag{4}
$$
Here $\operatorname{Lip}$ uses $r$. Sum over
the two opposite-chirality blocks and use the
lower bound on $w$. Approximation or direct
comparison gives (4) also for Lipschitz
multipliers. This argument does not assert
positivity on a list of individual propagator
heights within a contraction.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
