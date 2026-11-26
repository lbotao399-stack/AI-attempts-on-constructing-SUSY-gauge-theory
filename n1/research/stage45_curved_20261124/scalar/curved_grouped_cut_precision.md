# Curved grouped scalar cuts with their complete local Gaussian cost

24 November 2026, America/Los_Angeles. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, curved_scalar research agent.
Task: stage45-curved-20261124, [Issue 99](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/99),
under parent Issue 72. Mathematical input:
22fc7463f74da9aeb68d1882bbc27232365b4a8d.
Wilson–Majorana route; bounded C15 scalar component.

This note extends the **complete grouped positive-cut scalar Hessians**
from flat terminals to a volume-uniform link neighborhood of each chosen
flat terminal background. The neighborhood includes genuinely curved,
non-Abelian terminal fields. All initial flat holonomies remain arbitrary.
The kernel widths may be unequal. Their ratio is displayed throughout.

The conclusion is about the actual normalized scalar reference, every
specified positive-atom cut, its local analytic stationary field, and
the exact Gaussian integral of its complete quadratic Taylor polynomial.
It does not identify the local stationary value with the global compact
minimum. It does not infer a normalized interacting source estimate or
C15 completion. In particular a small plaquette condition alone is not
identified with the link neighborhood used here.

## 1. Exact inputs and the fields being varied

The immutable scalar input is
[fixed_group_scalar_precision.md](../../stage45_energy_rough_20261124/background/fixed_group_scalar_precision.md),
especially equations (1), (3), (12), (14), and (18)–(29).
Its initial positive-atom expansion and complete coefficient bounds are
[positive_reference_localization.md](../../stage40_connected_20261124/compact/positive_reference_localization.md),
equations (1)–(15). The present packet's
[coupling-uniform normalizer lemma](../kernel/coupling_uniform_normalizer.md)
is the additional input for the exact logarithmic kernel denominator.
Its separate scope review must accompany this application.

Keep \(k\ge1\), \(L=3^k\), and the whole history
\(U_0,\ldots,U_k\). Every \(U_i\), \(i<k\), remains an integration
variable. The exact nested forest coordinates of the input remove only
redundant gauge coordinates, whose original unit Haar factors remain.
Every nonforest link retains all three Pauli coordinates. The initial
reference may be the entire positive reference, or its stated finite
positive localization with the entire opposite tail retained in the
interaction.

Let \(U_k^{\,0}\) be any flat terminal field with the prescribed periodic
geometry. Its compatible holonomies are arbitrary. Use the input's
coherent staircase \(E_{k-i}(U_k^{\,0})\) at every history level.
In the retained frames write
\[
 U_{i,e}=E_{k-i}(U_k^{\,0})_e
                \exp(iu_{i,e}^{a}\sigma^a/2),\qquad
 U_{k,e}=U_{k,e}^{\,0}\exp(iz_e^a\sigma^a/2).
 \tag{1}
\]
These are coordinates on the **whole** field neighborhood. The repeated
Pauli index \(a\) ranges over all three values. No direction is suppressed.
The independent terminal angles are \(z\); all integration angles are
denoted by the existing list \(u\). Absolute coefficient estimates below
use the maximum of the absolute values of these individual coordinates.

Multiply the physical scalar exponent by \(g_{\max}^2\), exactly as in
the input. Let \(\mathcal A(u;z)\) denote this resulting dimensionless
action; this symbol is used only for the complete action in this note.
Thus
\[
 \mathcal A
 =\frac{g_{\max}^2}{g_0^2}S_j^+(U_0)
  +\sum_{i=0}^{k-1}\frac{g_{\max}^2}{g_i^2}
                         \sum_a V_{g_i,a}(U_{i+1},U_i),\qquad
 R=\frac{g_{\max}^2}{g_{\min}^2}.
 \tag{2}
\]
The kernel potential \(V_{g_i,a}\) and all width-dependent vacuum factors
are the literal quantities in input equations (1) and (3). The latter
factors cancel in comparisons using the same complete set of kernels;
they have not been dropped from the physical density.

Expand (2) by the input's positive-atom identities. Keep its entire
on-site reserve (21). Multiplying any of its other complete positive
atoms by an arbitrary real number in \([0,1]\) defines a cut action
\(\mathcal A^{\rm cut}\). The common terminal-only term is retained.
Every coordinate in (1) still occurs. A cut with a removed region can
therefore be treated on the full space, with the original on-site
potential on that region, before doing its compact integral.

At \(u=z=0\), every atom has value and first derivative zero. The input
uses \(H_0^{\rm cut}\) for the Hessian with respect to all integration
coordinates, \(h_L\) for its lower bound and \(B_L\) for its upper bound.
On the entire history-coordinate space it proves
\[
 h_L I\le H_0^{\rm cut}\le B_L I,\qquad
 h_L=\frac{(2/\pi)^{12}}
             {9842304\,k^2\,146124^{k-1}},\qquad
 B_L=R\left[16(2/\pi)^{-12}+\frac{20}{9}\right].
 \tag{3}
\]
At a curved field the individual atom Hessians need not
be positive. All later estimates bound their **complete differences**
from the flat Hessians in (3).

## 2. An explicit coefficient budget for every allowed atom cut

Use \(\alpha,c,A,M,N,\sigma_+\), and \(V_N=(2N+3)^4\) from the
positive-localization source. Here \(M_K\) is the uniform complex-strip
modulus bound of the actual repeated orientation symbols, and
\(\sigma_+\) is the resulting uniform Fourier-decay exponent. Their
source is equations (1)–(6) of
[positive_compact_reference.md](../../stage40_20261124/reference/positive_compact_reference.md).
They are fixed once for the entire canonical family. Retain precisely
the source definitions
\[
 c=\alpha/722,\quad \alpha=(2/\pi)^{12},\quad
 A=\sqrt{M_K+c},\quad
 M=A\left(\frac{1+e^{-\sigma_+}}{1-e^{-\sigma_+}}\right)^4.
 \tag{4}
\]
The integer \(N\) is exactly the depth-independent choice in that source's
equation (3), not the lattice period. Choose
\[
 0<s\le\min\{1/1000,\sigma_+/12\},\qquad
 0<a\le\min\{\sigma_+/8,1/V_N\}.
 \tag{5}
\]
In (5) the symbol \(a\) is the support exponent of the cited coefficient
norm. It does not alter the physical lattice spacing denoted by the same
letter in other source files.
Then \(2a+3s<\sigma_+\). Retain all winding labels on the cover.
For \(0<q<1\), use the source's exact sum
\[
 T(q)=\frac{32q(1+q)^7}{(1-q)^9}
                  +8\left(\frac{1+q}{1-q}\right)^8.
 \tag{6}
\]
A complete initial atom budget supplied by its equations (12)–(15) is
\[
\begin{split}
 B_{\rm ref}(a,s)={}&
 48A^2e^{8a+12s}T(e^{-(\sigma_+-2a-3s)})\\
 &+12M^2V_Ne^{aV_N+6sN+12s}\\
 &+[96(c+M^2)+384]e^{8a+12s}.
\end{split}
\tag{7}
\]
It sums the absolute coefficients of entire atoms over all anchors whose
declared support contains a specified link, with the source's support
weight. The factor \(2B_{\rm ref}\) used below also covers the extraction
of \((c/2)S_W\) in its equation (8): expanding that identity bounds the new
local absolute coefficient sum by twice the old local budget. The new
Wilson reserve is accounted for again in the finite overcount, so no
subtraction or cancellation is required in this upper bound.

For the history cells put
\[
 n_k=\sum_{i=0}^{k-1}81^i=\frac{81^k-1}{80},\qquad
 d_k=732 n_k.
 \tag{8}
\]
Thus \(d_k\) is the exact number of real integration coordinates in one
terminal cell; \(12\) more coordinates describe its four terminal links.

For a scalar atom, its coefficient norm at radius \(s\) is the sum of
the absolute values of **all** its Taylor coefficients times \(s\)
to their full degree. This includes its constant coefficient. The
rooted sum assigns an atom to every link on its entire support.
The support weight in this note is \(e^{a\,{\rm diam}_1}\), where
\({\rm diam}_1\) is the diameter in terminal-cell lattice distance.
The source's starting support weight dominates this one. Periodic
identification uses the shorter quotient distance while every original
cover path and its coefficient is retained.

The uniform kernel lemma proves, at every real center with path-average
norm at least \(1/2\), that
\[
 \|V_g-V_g(\text{center})\|_{s}\le\frac32,\qquad g>0,
 \quad s\le1/270.
 \tag{9}
\]
At the flat coherent history the center value is zero. This estimate
keeps all 81 ordered paths, all coordinate components, and the exact
field-dependent denominator. It is independent of \(g\).

A squared distance between two unitary words is exactly
\(2-\operatorname{Tr}(P Q^{-1})\). Every finite word introduced by
the input's cut identities has length at most \(40\): an unreduced
averaging path has length at most \(19\), its thin comparator has
length \(3\), a side-three plaquette boundary has length \(12\), and
an ancestry distance compares two links in its prescribed common frame.
The exact exponential series for every link therefore gives the uniform
norm bound
\[
 \|\|P-Q\|_{\rm op}^{\,2}\|_s\le4e^{60s}.
 \tag{10}
\]
The squared norm here denotes its analytic trace expression, continued
from real links; no complex operator norm is being differentiated.

The following explicit overcount follows directly from the source
identities. Each entry is the absolute coefficient sum of distance
primitives and kernel primitives per current side-three cell, before
any cancellation:

| Atom family | Distance coefficient sum | Kernel coefficient sum |
| --- | ---: | ---: |
| One-step positive cut, source equation (5) | \(<4096\) | \(<5\) |
| Coarse-action transfer, input equation (12) | \(\le3133740\) | \(384\) |
| Ancestry brackets, input equation (18) | \(\le244(k^2+1)\) | \(0\) |
| Absolute on-sites and ancestry leftovers | \(\le488\) | \(0\) |

Here is the full arithmetic for the two nontrivial rows. The one-step
cut has \(244\) nonforest links, \(486\) fine plaquettes and \(4\) coarse
links. The residual filling column bound is \(192\), so the sum of the
squared row lengths per cell is at most \(486\cdot192=93312\).
There are \(324\) averaged filling rows of length at most \(18\).
Its distance coefficient sum is consequently at most
\[
 \frac{244+1220+2(93312+244)+1080}{1704}
 +\frac{216\cdot324\cdot325}{1704\cdot81}
 +972
 <4096,
 \tag{11}
\]
and its kernel sum is at most \(216/1704+4<5\).
For the transfer identity the five lines give, in order,
\[
 420,\quad1968,\quad1920,\quad
 \frac{384}{81}\,324\cdot325=499200,\quad
 5412\cdot486=2630232.
 \tag{12}
\]
Their sum is \(3133740\). Its kernel coefficient is \(96\cdot4=384\).
All repeated occurrences on small periodic quotients are counted before
identification. The residual row bound in (11) follows equally by
summing the exact column bound on a periodic cover and dividing by the
number of cells; every translated pattern occurs once per cell.

All weights multiplying these families in input equations (14) and
(18)–(22) are at most one. The factor \(k^2\) in the ancestry row counts
its coefficient \(k\) and at most \(k\) links in each chain. There are
244 such chains per current cell. Keeping the original relative
on-sites as well as their replacement only increases the bound.
The remaining kernel copies, the positive excess-coupling atoms, and
the terminal-only term are covered by another \(32\) primitive units
per cell and the factor \(R\). The already counted initial positive
atoms acquire at most that same factor \(R\).

For \(k\ge1\), all these finite entries together are less than
\[
 2^{23}(k+1)^2.
 \tag{13}
\]
There are \(n_k\) current cells at all history levels inside a terminal
cell. A finite atom above has its terminal footprint within the
maximum-coordinate one-cell neighborhood of its anchor. Thus a fixed
root can meet at most \(81\) translated terminal anchors, and its
diameter is at most \(8\). Since \(81\cdot2^{23}<2^{32}\), an explicit
complete rooted coefficient budget for **all** cut atoms is
\[
 \boxed{\begin{split}
 \mathcal B_L={}&R\left[
 2B_{\rm ref}(a,s)
 +2^{32}e^{8a}(k+1)^2n_k
                \left(4e^{60s}+\frac32\right)\right].
 \end{split}}
 \tag{14}
\]
This estimates the full absolute coefficient sum, rather than the
coefficient sum after cancellations. It therefore applies unchanged
when arbitrary atom coefficients are decreased to numbers in \([0,1]\).
It is uniform in the initial canonical depth \(j\), volume, flat
holonomy, and every positive kernel width at a fixed value of \(R\).
No uniformity in \(k\) or in an unbounded ratio \(R\) is asserted.

## 3. Complete derivatives and the curved Hessian bound

Define two explicit constants from the full budget:
\[
 M_2=\frac{8\mathcal B_L}{s^2},\qquad
 M_3=\frac{48\mathcal B_L}{s^3}.
 \tag{15}
\]
For clarity, the elementary coefficient estimate supplying them is
as follows. If \(b_d\) is an atom's total absolute degree-\(d\)
coefficient, then for \(0\le r<s\),
\[
 \sum_{d\ge n}b_d\,d(d-1)\cdots(d-n+1)r^{d-n}
 \le\frac{n!}{(s-r)^n}\sum_{d\ge0}b_d s^d .
 \tag{16}
\]
Indeed the term of order \(n\) in
\((r+(s-r))^d\) is
\(\binom dn r^{d-n}(s-r)^n\).
Summing all differentiated indices counts every monomial occurrence.
Applying (16) with \(n=2,3\) and \(r\le s/2\) proves, including the
support weight,
\[
\begin{split}
 \sup_\xi\sum_{\eta}
       e^{a\,{\rm dist}(\xi,\eta)}
       |\partial_\xi\partial_\eta\mathcal A^{\rm cut}|
 &\le M_2,\\
 \sup_\xi\sum_{\eta,\zeta}
       e^{a\,{\rm dist}(\xi,\eta)}
       |\partial_\xi\partial_\eta\partial_\zeta
                              \mathcal A^{\rm cut}|
 &\le M_3 .
\end{split}
\tag{17}
\]
The indices range over all original real coordinate components at
every history level and, where differentiated, the terminal level.
The displayed sums do not introduce a factor proportional to volume.

Integration of the entire third derivative along the straight
coordinate segment from zero gives
\[
 \|H^{\rm cut}(u;z)-H_0^{\rm cut}\|_{\infty\to\infty}
 \le M_3\max\{\|u\|_\infty,\|z\|_\infty\}.
 \tag{18}
\]
The same bound holds in operator norm on the real Euclidean coordinate
space, because the Hessian is symmetric and its row and column bounds
agree. Thus on
\(\max\{\|u\|_\infty,\|z\|_\infty\}\le h_L/(4M_3)\),
\[
 \boxed{\frac{3h_L}{4}I
 \le H^{\rm cut}(u;z)
 \le\left(B_L+\frac{h_L}{4}\right)I.}
 \tag{19}
\]
This is an inequality for the **complete** Hessian on all retained
coordinates. Its proof never differentiates a compact nonnegativity
inequality at a nonminimum to infer a positive Hessian.

## 4. A volume-uniform analytic stationary field for every cut

The passage from the Euclidean inverse bound to a coordinate maximum
norm requires locality. Here it follows quantitatively from (17).
Put
\[
 \theta=\min\left\{\frac a2,\frac{a h_L}{8M_2}\right\},
 \qquad
 G_L=\frac{2d_k}{h_L}
             \left(\frac{1+e^{-\theta}}{1-e^{-\theta}}\right)^4.
 \tag{20}
\]
Conjugate a flat cut Hessian by multiplication with
\(e^{\theta\,{\rm dist}(X,X_0)}\) on every component anchored at
terminal cell \(X\). For \(d\ge0\) and \(\theta\le a/2\),
\[
 e^{\theta d}-1
 \le\theta d\,e^{\theta d}
 \le\frac{2\theta}{a}e^{ad}.
 \tag{21}
\]
The weighted row and column bounds (17) show that the norm of the
conjugation error is at most \(2\theta M_2/a\le h_L/4\).
The flat gap (3) and the complete inverse identity therefore give
\[
 |(H_0^{\rm cut})^{-1}(\xi,\eta)|
 \le\frac{2}{h_L}
       e^{-\theta\,{\rm dist}(X_\xi,X_\eta)},\qquad
 \|(H_0^{\rm cut})^{-1}\|_{\infty\to\infty}\le G_L.
 \tag{22}
\]
There are precisely \(d_k\) coordinates per terminal cell; the fourth
power in (20) is the complete four-dimensional geometric sum. On a
periodic quotient its sum is bounded by the corresponding cover sum.
The estimate holds for arbitrary cut geometry; translation invariance
of the Hessian is not assumed.

Choose the explicit radii
\[
 \rho_L=\min\left\{\frac s4,\frac{h_L}{4M_3},
                                      \frac1{4G_LM_3}\right\},
 \qquad
 r_L=\min\left\{\frac{\rho_L}{2},
                              \frac{\rho_L}{4G_LM_2}\right\}.
 \tag{23}
\]
For every \(\|z\|_\infty\le r_L\), the complete cut action has a
unique stationary point in the ball \(\|u\|_\infty\le\rho_L/2\),
with
\[
 \boxed{\|u_*^{\rm cut}(z)\|_\infty
       \le\frac43 G_L M_2\|z\|_\infty\le\frac{\rho_L}{3}.}
 \tag{24}
\]
It depends holomorphically on every terminal coordinate in the open
polydisc. The radii depend on \(k,R\) and the original source constants;
they are independent of volume, initial canonical depth and an overall
common rescaling of all positive widths.

Here is the full contraction argument. At \(u=z=0\) the gradient
vanishes. The mixed second derivative estimate gives
\[
 \|\nabla_u\mathcal A^{\rm cut}(0;z)\|_\infty
                                      \le M_2\|z\|_\infty.
 \tag{25}
\]
Use the fixed-point map
\[
 u\longmapsto u-(H_0^{\rm cut})^{-1}
                          \nabla_u\mathcal A^{\rm cut}(u;z).
 \tag{26}
\]
Throughout \(\|u\|_\infty\le\rho_L/2\), \(\|z\|_\infty\le r_L\),
its derivative norm is at most \(G_LM_3\rho_L\le1/4\), by (18).
Its value at zero has norm at most \(\rho_L/4\), by (23) and (25).
It maps that full ball into the ball of radius \(3\rho_L/8\).
Contraction proves uniqueness and (24), including its factor \(4/3\).
The same complete coefficient bounds prove complex contraction,
and its successive iterates converge uniformly on every smaller
polydisc. This proves holomorphy without a finite-volume norm loss.
For real \(z\) the stationary point is real and (19) applies there.

Taking all cut coefficients equal to one gives the actual uncut
scalar stationary field on this domain. This statement uses all
non-Abelian terminal directions; it is not restricted to a Cartan
background. For example arbitrarily small, noncommuting terminal-link
rotations give nonidentity plaquettes while satisfying (23).

## 5. Common-background cut determinants and the retained linear force

Let the terminal field be real in (23), and center all comparisons at
the **uncut** stationary point \(u_*(z)\) given by (24). Let \(J\)
contain the terminal-cell footprints of all deleted atoms, including
their terminal dependencies. As in the input, a footprint is fixed
before any later covariance, fermion or source expansion. Put
\[
 \lambda_L=\frac{3h_L}{4},\qquad
 \Lambda_L=B_L+\frac{h_L}{4},\qquad
 \kappa_L=\frac{\Lambda_L}{\lambda_L}.
 \tag{27}
\]
For the unlocalized initial reference, deleted long atoms can make \(J\)
the whole finite volume. A bounded collar statement requires the source's
finite positive localization, with its full opposite tail retained in
the exact interaction. The estimate below always charges the actual
union \(J\); it never replaces a long footprint by a shorter one.
Both the uncut and cut Hessians at this common center satisfy (19).
Their difference is supported on the original deleted footprints;
therefore its rank is at most \(d_k|J|\). It need not be positive.
Conjugating by the cut inverse square root and taking the complete
positive real determinants yields
\[
 \boxed{\kappa_L^{-d_k|J|}
 \le\frac{\det H(u_*;z)}
          {\det H^{\rm cut}(u_*;z)}
 \le\kappa_L^{d_k|J|}.}
 \tag{28}
\]
Every nonunit eigenvalue lies between \(\kappa_L^{-1}\) and
\(\kappa_L\); at most \(d_k|J|\) are nonunit. This proves (28)
also when the difference is indefinite. Replacing its lower bound by
one on a curved field would be unjustified.

The cut action usually has a nonzero linear term at this center.
Its gradient \(f=\nabla_u\mathcal A^{\rm cut}(u_*;z)\) is supported
in \(J\), since the full gradient vanishes there and the difference
is the sum of the deleted atoms. Equations (17) and the vanishing
of every atom's flat gradient give
\[
 \|f\|_2^2\le d_k|J|\,M_2^2\rho_L^2,\qquad
 0\le\mathcal A(u_*;z)-\mathcal A^{\rm cut}(u_*;z)
      \le\frac{d_k+12}{2}|J|\,M_2\rho_L^2.
 \tag{29}
\]
For the value bound, integrate the complete Hessian of the deleted
atom sum twice along the coordinate segment from zero. There are
at most \((d_k+12)|J|\) coordinate components in its footprint.
The row bound \(M_2\), and the inclusion of every terminal coordinate,
prove (29). The lower inequality uses the actual real positive atoms.

Define the two Gaussian integrals using the complete degree-two Taylor
polynomials of the respective scalar actions at this same center,
with Lebesgue measure on all real history coordinates and exponent
divided by \(g_{\max}^2\). These are auxiliary exact quadratic
integrals. Completing the cut square, while retaining its constant
and linear terms, gives the identity
\[
\begin{split}
 \frac{\displaystyle\int
 e^{-[\,\mathcal A^{\rm cut}(u_*;z)+f^Tv+
                       v^TH^{\rm cut}(u_*;z)v/2\,]/g_{\max}^2}\,dv}
 {\displaystyle\int
 e^{-[\,\mathcal A(u_*;z)+v^TH(u_*;z)v/2\,]/g_{\max}^2}\,dv}
 ={}&\left(\frac{\det H}{\det H^{\rm cut}}\right)^{1/2}\\
 &\times
 \exp\!\left[
 \frac{\mathcal A-\mathcal A^{\rm cut}
          +f^T(H^{\rm cut})^{-1}f/2}{g_{\max}^2}\right].
\end{split}
\tag{30}
\]
All entries on the right are evaluated at the stated common center.
Consequently this ratio lies between
\(\kappa_L^{-d_k|J|/2}\) and
\[
 \boxed{\kappa_L^{d_k|J|/2}
 \exp\!\left[
 \frac{|J|\rho_L^2}{2g_{\max}^2}
 \left((d_k+12)M_2+
                      \frac{d_kM_2^2}{\lambda_L}\right)\right].}
 \tag{31}
\]
The determinant, the scalar value and the completed-square cost all
depend only on the actual footprint. There is no exterior-volume
factor. Their dependence on \(g_{\max}^{-2}\) is retained exactly.
In particular (31) does not claim that a fixed curved scalar cost
is paid by an inverse-square-root or inverse-fourth-root rare
exponent.

## 6. What is proved and what remains

The complete grouped normalized scalar reference now has:

1. an explicit all-degree, rooted coefficient budget uniform in the
   starting canonical depth and volume at fixed group length and
   bounded width ratio;
2. complete positive Hessians for every original positive-atom cut
   on a per-link neighborhood of each flat-holonomy reference;
3. local analytic stationary fields with explicit radii independent
   of the overall coupling and volume;
4. a two-sided local determinant comparison and the exact retained
   cut linear-force/completed-square cost at a common curved center.

The new neighborhood is stated in link coordinates around a chosen flat
field. It is not the entire intrinsic small-curvature domain, and it is
not the entire real compact field space. The Gaussian calculations in
(28)–(31) do not replace the actual compact integration, Haar Jacobians,
interacting Majorana polynomial, original source dictionary, or signed
physical normalization. All those factors remain in the exact
construction. In particular Hessians at two different stationary
points have not been declared to differ by finite rank.

The next use would combine this common-background scalar comparison
with an actual curved nonlinear compact remainder and the full
rough-history fermion/source weights in one normalized integral.
The incoming canonical family is still a declared input; the entire
previous interacting output has not been proved to belong to it.
No B08, C14 or C15 point is requested from the present result.

The associated exact finite replay verifies the coefficient arithmetic,
the complete positive-atom identities used for the budget, and
indefinite finite-rank determinant/linear-force controls. Its finite
scope is separate from the analytic argument above.
