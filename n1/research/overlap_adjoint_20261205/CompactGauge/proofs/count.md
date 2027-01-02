# One denominator and all the component sectors

## Exact counting

Use the physical external value one in [the component lift](index.md).
Write $V=n_N^4$. In an ordered based flat component sector $f$,
parallel transport on the universal lattice and the assigned
translations identify the component field up to based gauge.
There are $|F|^{V-1}$ such transforms, acting freely by
connectedness of the lattice graph. The four positive edges per
site give Haar weight $|F|^{-4V}$. Choose the based representatives
with component holonomies on the four seams. With $\mathfrak C_f$
the affine set of corrected face classes (empty on obstruction),
the integral of a word $B$ is

$$
 I_G(B)=|F|^{-3V-1}|\Gamma|^{3V-3}
 \sum_{\substack{f\in\operatorname{Hom}(\mathbb Z^4,F)\\
                  \mathrm{based\ holonomies}}}
 \frac{|\Gamma|^3 |H_f^0(\Gamma)|}{|H_f^1(\Gamma)|}
 \sum_{\substack{[C]\in\mathfrak C_f\\\mathrm{correction\ classes}}}
                    \widetilde I_{f,C}(B).
$$

Here $H_f^k$ denotes cohomology with the transported kernel
coefficients. Indeed in [the Haar expansion (7)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/a77ff35846616ae7c7b52d796c7dac6aab4981ad/n1/research/overlap_adjoint_20261205/compact_bv_sqcd_20261228/component_sum.md)
the size of the boundary group is

$$
 |B_f^2|=\frac{|\Gamma|^{4V}}{|Z_f^1|}
 =\frac{|\Gamma|^{4V}|H_f^0|}{|H_f^1||\Gamma|^V}.
$$

The one-cell complex has differential given by the signed sum
of the four transports minus identity, in the corresponding
missing axis. The interval contraction of [the torus proof](toral.md)
identifies those groups at every subdivision, also with finite
coefficients. At $f=1$ the displayed relative factor is one
and the classes are $\Gamma^6$. All Haar measures upstairs
are probabilities, so there is no extra link multiplicity.
For a pure finite group the empty integral reduces to
$|G|^{-3V-1}|\operatorname{Hom}(\mathbb Z^4,G)|$.

Use the formula on invariant words. In a lifted contractible
chart put the **whole** tuple of arguments into a common
parallel component frame and take its $F$ average. Products
need only be invariant jointly. For uncontracted rows retain
the complete vertex action as well. One implements it by
pushing from the seam representative with independent uniform
component gauges away from the base point and the original
connected gauge action. This recipe retains their joint law
also as arguments of Borel tests. It includes the component
actions on the torus, spin, ordered paths and counterterms.
Taking the base point off the support or averaging the global
choice gives the same invariant integral. Using conjugacy
representatives instead requires the full orbit sizes.

Let $J_{f,C}$ be the simple-factor integral and $I^T_{f,C}$
the torus integral upstairs. For a product of lists they
multiply with the sign of the permutation of odd slots. For
a joint test use their product measures before applying that
test and all projections. In particular the common reference
after dropping the first two counting factors is

$$
 R_N=J_{1,1}(1)I^T_{1,1}(1)>0,\qquad
 \frac{I_G(1)}{|F|^{-3V-1}|\Gamma|^{3V-3}R_N}\ge1 .
$$

All empty terms are nonnegative by [orientation](finite.md).
This applies to every nonnegative mass and needs only the
trivial term. For the
absolute vacuum lower bound one can use the same identity
link balls as in [the regulator estimate](regulator.md).
At no stage do we divide by a twisted Pfaffian.
