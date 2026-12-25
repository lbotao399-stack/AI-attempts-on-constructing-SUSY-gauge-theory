# An isolated passage conditional on the first auxiliary gauge field

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap C14.2, C17 and C18.
Li Botao, operator. OpenAI Codex GPT-6 /root, 25 December 2026 UTC.
Use [moving (1)–(3)](overlap_division_moving_dec24.md)
through **4a49e423f0fb4d059845b6239647911113524a84**,
[passage (1)–(4)](overlap_division_passage_dec24.md),
blob **3bd287a89c41638c7a064e2696c8ba85c6715346**,
and [November §§7.1, 8.7.2, 10.1](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02).
The variation estimate of moving concerns the
ket at fixed later links. This requires a
conditional law with the first block likelihood
still present.

## 1. The selected fine links

Use $V$ for the original links and $U$ for
the first auxiliary output. Condition on the
latter, all later draws and all reference tags,
including the predictor alternatives, in the
law $d\mu$ of retained §1. The input repair
can be ignored here: the original ket has
no such dependence and the tree is raw.
Hold fixed also the complement of a selected
set of positive fine bonds. Use distance
greater than $C_L$ between those bonds, with
$C_L$ larger than twice the diameters of all
first-step predictor and choice windows and
their incident plaquettes. Use the full support
of each possible formula, including branch
tests. At fixed $L$ these radii are finite.
There is then at most one selected link in
each affected factor of the conditional law.
The selected links are independent under
this conditional **gauge** law. The Majorana
ket is still an integrand.

For one such link $e$, denote its six staples
by $V_f$ in the orientation of passage §1,
and its affected coarse bonds by $\mathcal D_e$.
Include all bonds with an endpoint frame
reading $e$. Let $V^{(0)}$ be the array in
that window with $V_e$ set to $V_1$, the first
staple. Use the chart
$V_e=\exp(\mathrm i v\cdot\sigma)V_1$.
Choose a small fixed $\delta>0$ below and
require:

1. all needed fine plaquette chords in a fixed
   enlargement of the window at $V^{(0)}$ are
   at most $\delta$, and the other staples have
   distance at most $\delta$ from $V_1$,
2. all the chords of $U_b Q_b(V^{(0)})^{-1}$
   for $b\in\mathcal D_e$ are at most $\delta$,
3. $|v|\le r_0$, for a fixed chart radius
   $r_0$ chosen first.

The first two requirements are tests of the
complement with the conditioned data. Use
a simply connected lattice box on the cover
large enough for closing the finite paths
inside it. If $r_0,\delta$ are sufficiently
small at fixed $L$, the site frames and
predictors concerned are on their minimizing
branches on the entire tested ball. Indeed
in a fixed axial gauge at $V^{(0)}$ all
internal links differ from identity by at
most $C_L\delta$, by closing the paths and
sorting them with the plaquette bound.
The varying link stays within
$C_L(\delta+r_0)$ of identity. Analyticity
and uniqueness on this neighborhood follow
from §8.7.2. The selected transformation
of coordinates can be held fixed while
varying $v$. Gauge covariance gives bounded
first and second derivatives with constants
depending only on the fixed step. All the
affected choice densities relative to the
reference tags are then one. Unaffected
choice densities, including possible zero
ones, have no $v$ dependence.

Failure implies at least one microscopic
flag in the enlarged window or (3) of
[retained §2](overlap_division_retained_dec24.md)
there with a fixed $c_*>0$. Indeed if all
actual plaquette chords are at most $\tau(y)$,
the distance from $V_e$ to $V_1$ and
the distances among staples are at most
$C\tau(y)$. Changing to $V^{(0)}$ costs
at most $C_L\tau(y)$ on plaquettes and
on the minimizing predictors. All three
requirements then hold for sufficiently
large $y$ if the actual noise chords are
at most $\delta/3$. Take $c_*=\delta/3$.
Use this implication only on the measure
with its actual choices.

## 2. The conditional Hessian

On success, let $p(v)$ now be the conditional
density **restricted to the chart and normalized
there**. Its negative logarithm, up to a
constant, is the function of passage §1 plus
$$
       \beta_N\kappa
                \sum_{\substack{b\in\mathcal D_e\\
                                \mathrm{coarse\ bonds}}}
                   s\big(U_b Q_b(V)^{-1}\big).                     \tag{1}
$$
Here $\beta_N$ is the fitted input coefficient
of the gauge kernel, $\kappa>0$ its fixed
noise parameter and $s$ with a group argument
is the Wilson price. The original six face
weights still use $\beta_{\rm bare}$ and
their smooth collar. Their ratio of inverse
couplings is bounded above and below.
Write the price in (1) as half the squared
normalized Hilbert–Schmidt distance of
$U_b$ and $Q_b(V)$. In every unit direction
its second derivative is the squared norm
of the first predictor derivative plus an
inner product with $Q_b(V)-U_b$. The last
term is bounded below by $-C_L(\delta+r_0)$.
The gradient at zero is bounded by
$C_L\delta$. Thus the nonnegative part of
the added Hessian imposes **no upper
restriction on the fixed stiffness**.
First take $r_0$ small enough for the lower
bound from the six faces to absorb the
negative part with a fixed reserve, then
take $\delta$ small compared with $r_0$.
After delay the smooth Jacobian and collar
have bounded Hessians and gradient. We have
$$
    c_L\beta_{\rm bare}\,1\le(-\log p)''
                      \le C_L\beta_{\rm bare}\,1,\qquad
       \|(-\log p)'(0)\|\le c_L\beta_{\rm bare} r_0/4.              \tag{2}
$$
The minimum is inside the half-radius ball.
Consequently (1)–(2) of passage hold with
these constants on this conditional law.
In particular both the mean transport
contraction and the centered integral with
one derivative hold with their original
powers of $\beta_{\rm bare}$. This deduction
uses the two-copy integral proof in passage
§1 on the entire convex ball in (2). It
does not differentiate any predictor test
or a chart boundary.

## 3. Segment estimate

Use $m$ original site coordinates and $b'$
segments satisfying passage §2, with the
above fixed larger spacing for selected bonds
inside a segment. Enlarge the separation there
between segments and from the word from
$20a^{-1/100}$ to $30a^{-1/100}$.
Take $m+b'\le a^{-1/2000}$, and a scalar
matrix element $P$ of the indicated product
with the single-use bond property. Other
multipliers of norm at most one may depend
on the complement and the conditioned data.
Let $\Lambda$ be a linear functional on
the output ket of norm at most one, fixed
under changes of all selected links. Then
$$
 \boxed{\displaystyle
    \frac{\left|\int P\,\Lambda(T_{I,s})\,d\mu\right|}{\mathcal Z}
       \le K_s'[C(1+m)^{13/100}y^{\varepsilon/2}]^m
                                                       y^{-b'/32}.} \tag{3}
$$
Use exactly the telescoping within each
successful segment of passage §2 with
$M=\lceil C_1\beta_{\rm bare}\log\beta_{\rm bare}\rceil$
bonds and $C_1$ large after $L$. The derivative
now acts on $T_{I,s}$ with all later arguments
held fixed. In particular its output rows
change as in moving §1. Conditional laws and
kernels on other selected bonds are unchanged,
since the conditioning windows are disjoint.
At a failed segment leave the product intact.
Restore all restricted probabilities, including
the chart restrictions in successful terms,
before dropping tests in the absolute integral.
At each failed segment one can sum over at
most $C_L M$ candidate prescribed events of
§1, keeping one event per failure. The new
spacing gives the separation in moving (2)
including the displacement of the event
within its window. Apply that estimate to
all the distinct derivative and event probes
at once. Each segment costs at most
$$
 (1-c_L/\beta_{\rm bare})^M+C_L y^{-1/16}
                      +C_L M e^{-c S_y^2}\le y^{-1/32}.
$$
This gives (3). A fixed functional of larger
norm incurs its norm **once** outside the
bound, in particular for the complete-line
evaluation of retained §1.

On a coordinate-monotone portion of a path
in the short lifted boxes of passage §3, take
every $d_L$th edge for the selected set, with
$d_L$ a sufficiently large fixed multiple
of the new window radius. Path distance $l$
implies maximum distance at least $l/4$,
up to the end edges. Leave gaps of
$\lceil 300 a^{-1/100}\rceil$ steps between
segments. For $1\le m\le a^{-1/10^6}$ take
$$
              b'=\left\lceil
                  400m\log(1/a)/\log y\right\rceil .
$$
The total number of steps used is at most
$b'(d_L M+\lceil300a^{-1/100}\rceil)$, less
than $\lceil a^{-1/20}\rceil$ after delay.
Thus the isolated passage giving (4) of
passage or (5) of [profiles](overlap_division_profiles_dec24.md)
still gives $K_s'a^{8m}$ before the site
prefactors. This bound is for the signed
integral. An arbitrary link-dependent
functional of the ket requires a further
use of positivity.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
