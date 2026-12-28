# One choice of scales and a physical state at every interior coupling

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · PR #1093 · overlap-adjoint-20261205 · 28 December 2026 UTC

Li Botao, operator. OpenAI Codex GPT-6 /root.
Input bcd9aa29d366cc5593b7d901f517f9459396ab48.
Adjoint overlap, the choice of physical limit in the Xu application.

## 1. Statement

Use the estimates of Application §1 and the works pinned
below with their hypotheses, including the cited
[November inputs](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02).
We revisit the parameter and subsequence choices in those
arguments. We keep the finite integral and its normalization
throughout. In particular the auxiliary magnetic torus never
replaces the physical one.

Use A with periodic $SU(2)$ links, zero angle, trivial imposed
center, fixed smooth collar and one adjoint Majorana half-overlap
with antiperiodic spin on all four axes. Use the positive
exponent, the original orientation and all saturated coefficients.
Take the physical side $d_i=3^i$, original ratios $L=3^k$,
$a_s^1=(n_0L^s)^{-1}$, $n_0=32\cdot3^{j_0}$ and bare depth
$N$. Write $\delta$ for the displacement, with
$$
       I=[0,R_x/8],\qquad I'=[C_1,R_x/8],\qquad
       J\Subset\operatorname{int} I' ,\qquad x_*=x+\delta .
$$
Here $J$ is a nonempty compact interval, possibly a singleton.
Use the actual coupling fit of Original (1),
$$
       \beta_0^1=x_*,\qquad
       \beta_{\rm bare}=\beta_N^1-2\kappa,\qquad m=0 .
 \tag{1}
$$
The fitted bare parameter may depend on the period as well
as the depth and displacement. Keep the physical unit $a_0^1$
fixed. Choose the one local separated Ward test of Fit (12)
for $J$. Use the original contact conventions. Additional
volume-size or thermal calibration tests are not used for
this selection.

**Theorem.** With the indicated construction estimates the
following choices are possible.

1. There are common scales for the two integrations of
   Application §1 and an infinite set of original depths.
   They can be fixed **before** specifying $\delta\in J$.
   At each sufficiently large period and beyond a depth
   depending on that period, the original Ward fit has
   positive determinant, zero mass and bare derivative
   between one and three, and the physical dividing
   estimates of both integrations hold, throughout $J$.
2. For every $\delta\in J$ there is a joint selection of
   depth limits at fixed periods and then a four-space limit
   $\omega_\delta$ of the normalized hierarchy of local
   fields. In this limit the older vacuum energy is zero,
   the two integrations have the identification in Older
   (10), and the supersymmetry and reconstruction results
   of Application hold. In particular for the chiral
   field $\varphi$ there is a number $\gamma>0$ independent
   of $\delta$ with
   $$
      \omega_\delta(\varphi(x_1)\varphi(x_2))
            =\xi_\delta\ge\gamma\quad(x_1\ne x_2),
       \qquad v_\lambda^2=\xi_\delta
           \quad\text{in almost every pure sector}.
      \tag{2}
   $$
   The same $\gamma$ works for all such selections with
   these scales and the prescribed bilinear normalization.
3. The choices can be made so that any **countable** set of
   displacements has one common depth subsequence realizing
   all its fixed-period data. A sequence of the resulting
   four-space states, with possibly different displacements,
   has a subsequence whose local data converge to data of
   an iterated physical limit, allowing the displacement to
   vary with the period in this last auxiliary limit.
   That limit still has zero energy and the field identities
   and multiplicities of the selected theory.

In particular the words "almost every" for the displacement
in Application (7) can be replaced by **every** $\delta\in J$
under the cited inputs. The sector qualifier still applies.
The statement here allows the positive spectral threshold in
that implication to depend on the selected theory. Nor is a
jointly measurable choice of limits as a function of the
coupling required. The probability and disintegration statements
are made within each chosen theory.

### Order of the initial choices

Use first the two nonnegative magnetic test profiles $f,g$
of Pair (disjoint supports in a common chart and positive
integrals). Take the finite pre-ratio reserves, $L$, the
slot weight $h$, the reference $x$ and the least admissible
$n_0$ as in Application §1, including the requirements of
Denominator, Fit and Slope. In particular $n_0$ is between
$C_L b(x)$ and $3C_L b(x)$, $b(x)=\lceil(\log x)^2\rceil$.
Take $x$ large enough that the interior interval is nonempty.
The side $b$ for the auxiliary magnetic comparison is the
least allowed power of three with
$$
       x^{1/4}S_x^{-3/8}\le n_0 b<3x^{1/4}S_x^{-3/8},
                  \qquad S_x=\exp((\log\log x)^2) .
 \tag{3}
$$
It is fixed from here on. Use P for this torus with periodic
spin and magnetic flux in plane 12. A comparison at the same
side as A in the vacuum calculation is denoted separately
by $\mathrm P_i$. There is only one physical vacuum
denominator in each A expectation.

## 2. Accounting for the exceptions

Start with the simultaneous normal-family selection $(N_j)$
of Vacuum §5, retaining every period and shift needed for
the recursion there. It is independent of the particular
real displacement. Taking a subsequence of these depths
does not change the selected analytic functions. The following
checks are for $d_i\ge b$ and we may increase the lower
bound on $i$ finitely many times.

**Dividing in A.** In the notation of Denominator, (1)–(2)
there give, for $V_0(i)=(d_i n_0)^4$,
$$
 \begin{aligned}
  D_i(\delta)&\ge \exp((M-H_*)V_0(i)),\\
  D_{i,N}(\delta)&\ge\tfrac12\exp((M-H_*)V_0(i))
                                      &&(N\ge N_1(i)).
 \end{aligned} \tag{4}
$$
These bounds include every $\delta\in I$. Thus in Target §2
one can take $w_0=|M-H_*|+\log 2$ on the entire retained
sequence. Target (3)–(4) then work at every fixed original
level. This removes both the Fatou selection for bounded
deficits and the fixed-period zeros from the physical
division step. The constants for local observations in
Volume and for the return of the scalar in Common §4 can
use this single $w_0$.

**Calibrating.** The inverse coupling and wave are given
by Trajectory §§1–2 and Hierarchy (1). No analyticity
exception is used for these fits. The exclusions for the
mass reading in Target §2 and Original §1 come from
nonidentity of entire functions at individual regulators.
Here the relevant reading is the AP one of Ward §§1 and
4. Use Fit (3)–(4) and Slope (1). Uniformly on $J$, for
all sufficiently large periods and $N\ge N_2(i)$,
$$
       c_1=s_2=\tau_2=0,\qquad -c_2\tau_1>0,\qquad
       \mathfrak m(0)=0,\qquad
       1<\mathfrak m'(0)<3 .
 \tag{5}
$$
The derivative is in $D_m=m+(1-m)D$ at fixed gauge
parameter. We may always discard finitely many depths
in each fixed-period limit. There is no need for (5)
with a growing support or a different sink profile.
Indeed, by Original §§2–3 the field selection rule and
the recursion for the local soft mass are exact at zero
bare mass and neither the determinant nor its inverse
enters the estimates on the massless hierarchy. The
physical mass condition is precisely the local one in
Limits §1. The interval statement concerns that test.
It would not justify retaining a finite list of arbitrary
extra Ward conditions.

**Energy.** By Trace §1 the nonzero condition (3) there
is $D_i(\delta)>0$ for the fixed box. This holds by (4).
In the notation of Vacuum (13), the limiting relative
partition function for $\mathrm P_i$ is
$r_i=D_i^{\mathrm P_i}/D_i$. It is strictly positive.
For clarity, Rate §5 or the positivity argument in Vacuum,
Lemma 5 gives this on $I$. Off the finite zero sets, the
logarithmic derivative is $-4\varkappa_i d_i^4 e_i$.
Integrability of $|e_i|$ in that argument bounds the
logarithm on approach to a putative isolated zero. The
initial magnetic lower bound and the finite recursion
Vacuum (16a) exclude an identically zero ratio. This
use of the analytic recursion on the earlier boxes does
not require that those boxes occur in the physical
selection.

At a given period, each further extraction thus gives
the same energy, since
$$
  e_i(\delta)=-\frac{\partial_\delta r_i(\delta)}
                     {4\varkappa_i(\delta)d_i^4 r_i(\delta)},
        \qquad
  \varkappa_i=\frac{\pi^2}{3}\lim\partial_\delta\beta_N^1
                    \ \ge\ \frac{398}{399}\frac{\pi^2}{3}.
 \tag{6}
$$
The derivative limits are those fixed in Vacuum §5.
Use (13) there at the specified displacement, with (4)
and the positive ratio. There is no inference of a
pointwise formula solely from an integral inequality.
By Uniform energy (1), also for every further choice,
$$
                \sup_{\delta\in J}|e_i(\delta)|
                      \le C_{J,\epsilon}\, d_i^{-1/2+\epsilon}.
 \tag{7}
$$
Consequently one may take the whole period sequence
beyond the onsets for this scalar, or any of its
subsequences. The scalar tends to zero even if $\delta$
varies with $i$. Volume §4 and the argument of Vacuum,
Lemma 7 apply to limits with bounded deficits. The
algebra normalization $a_i$ is bounded and bounded away
from zero there and the current coefficients converge
after extraction. In particular $e=\lim e_i=0$. This
is the hypothesis needed in Symmetry §6. No removal
of a set of couplings from the pressure estimate remains.

## 3. A schedule independent of the displacement

There is a small issue with taking limits of families.
In Common (1) the auxiliary starting parameter $x^2$
uses $x_*$ itself. Even a bounded change in this parameter
can change an integer window length at some level. We
choose **one** auxiliary reference while always keeping
the physical $x_*$ of (1).

Fix $\delta_c\in J$. Write $\ell_1=\log L$ and let $s_1$
be the starting original level for the second integration.
Take
$$
    a_0^2=a^1_{s_1},\qquad
    x^2=x+\delta_c+\frac3{\pi^2}s_1\ell_1,\qquad
    a^2_\sigma=a^1_{s(\sigma)},\qquad
    \beta^2_{N_2}=\beta_N^1(\delta) .
 \tag{8}
$$
The superscripts are scheme labels. The level map and
$N_2$ are those of Common (4). All sides in sites agree
at matched levels. In particular P uses this same level
map. We prove
$$
      |\beta_0^2-x^2|<r_0^2/40,\qquad
      e^{-u_0^2}\mathcal Z_A\ge e^{-C V_0^2},
          \qquad r_\sigma^2=\frac{x_\sigma^2}
                                      {(1+\log x_\sigma^2)^{30}}
 \tag{9}
$$
at every $\delta\in J$, beyond the physical onset for
each period. $V_0^2$ is the number of sites of the second
terminal torus. No fit is made to $x+\delta_c$ on A.

**Levels.** Include the short-range and high-order lists
of Application and Functional in Integration §1. The
pre-ratio requirements, including all finite cover orders
at that index, are imposed before choosing $L(j)$. Choose
$L(j)=L^{k(j)}$ with $k(j)\mid k(j+1)$ and then the
fixed-ratio constants, meshes, slot weights and entrance
delays at that index. Here $k(j)$ denotes the exponent
of the ratio only. Write $m(j)$ for the separate integer
called $k(j)$ in Integration (2). Thus
$Q_s=32\cdot3^{m(J_s)}$, with $m(j)$ nondecreasing and
chosen **after** $L(j)$. The side tests below include
$n_s\ge Q_s$. Comparisons using $2/\sqrt{x_*}$
in Products (1) have uniform bounds with their inverses
on the given compact interval. No delay tests use the
output of an infinite-volume limit.

Apply the residue argument of Common §1 to the sequence
$(N_j)$ above. In the first infinitely recurring residue
take $s_1$ as large as necessary. At a subsequent plateau
starting at level $b'$ in its recurring residue modulo
$k(j)$, take a depth in that residue above the initial
margin. Take a recurring subresidue modulo $k(j+1)$
among the remaining depths. It is reachable by adding
whole steps of length $k(j)$ to the chosen depth.
The plateau end can therefore be moved arbitrarily far
into that subresidue, past all recovery and ramp margins
and the next required entrance. This leaves infinitely
many later depths there. This construction permits all
the plateau lengths in Short §1. It also permits
$d n_0 L^{s_1}\ge b_0^2$ for the smallest side $d=b$
with $b_0$ the second window, since the left side grows
exponentially in $s_1$. The later side tests are those
of Integration §1. The schedule is independent of which
period and displacement are being evaluated.

**Continuation.** Here are the changes in the proof of
Common §§3–4. At a matched level put $s=s(\sigma)$ and
$X=x_\sigma^2$. The center comparison in Common (8) becomes
$$
  |c_s^1+\delta-c_\sigma^2|
        \le C(1+\log X)^{1/100}+\max_{\delta\in J}|\delta-\delta_c| .
 \tag{10}
$$
Indeed apply that center calculation with $\delta_c$ and
then add $\delta-\delta_c$. The reference radii, $S$ and
window comparisons do not involve the fitted bare parameter.
In particular $r_s^1\le(5/4)r_\sigma^2$ still holds. In
(8) the slope $3/\pi^2$ matches the two **centers**.
Above $s_1$ the reference values $x_s^1,x_\sigma^2$ both
grow with slope $11/(3\pi^2)$ in log inverse spacing,
as in Integration §1. Retain (9) of Common at $s_1$.
For the actual first flow use
$$
         |\beta_s^1-c_s^1-\delta|
                        \le (r_s^1-r_0^1)/4
$$
as in Common (10). The second flow is inside its half
radius at the common bare end by this inequality and (10).

Take the smallest second level $\sigma$ reached within
the half radii. Use the two intermediate-box comparisons
of Common §§2–3. Their side, wave choices, reserves and
the separation of plateau windows are functions of the
reference data, now fixed. The original first-flow input
uses its fitted $\delta$. The bare ratio observed on the
two intermediate boxes is the same, since they have the
same lattice, bare action and operators and are evaluated
with the same $\beta_N^1(\delta)$. Thus (11)–(12) there
apply, with zero difference for the short case $q=N_2$.
On propagating back to $\sigma$ we have Common (13)
with the additional bounded term of (10). Since
$$
    \frac{(1+\log X)^{1/100}+\max_J|\delta-\delta_c|
                  +X(\log X)^{21}/\sqrt{S_X}}
         {X/(1+\log X)^{30}}\longrightarrow0 ,
$$
increase $s_1$ so that the whole right side, including
its constants, is at most $r_\sigma^2/100$. This choice
is simultaneous because $X\ge x^2$ and $x^2$ increases
without bound with $s_1$. The relative deviation at
$\sigma$ is then at most $5/16+1/100<1/3$. If $\sigma>0$
the next step would cost at most $11/30+1/40<1/2$ in
the next radius, contradicting minimality. At $\sigma=0$
Common (9) improves the relative bound to
$5/400+1/100<1/40$. This proves the first part of (9).

Finally return the scalar as in Common §4. The matched
intermediate side at $s_1,0$ is fixed. The per-site
scalar difference there is bounded by the two vacuum
estimates on the very same bare box. The return to the
physical side uses the two bounds on changing sides
from that proof. Use (4) and Target (3) at $s_1$.
This gives the second part of (9), uniformly. The
increments at any fixed further level give the corresponding
lower bound there. This argument changes the auxiliary
center only in the control of the allowed band. Both
fits in the two integrations have the original numerical
bare action. At every fixed order one still uses the
specified columns and contact subtractions of that
integration.

## 4. The choices of limits

**At one parameter.** For fixed $\delta$ the selections now
proceed as in Application §1. The exclusions in Original,
step 2 and Vacuum, Theorem 1 there have been supplied
directly in §2. The schedule (§3) uses (9) at the same
places as Common (2)–(3). Here are the data whose
selection matters.

* At each fixed period keep the older fields and single
  label matrices, all current choices and the fitted
  and reference data at each fixed level. In the second
  integration retain every finite list of physical fields
  in Limits and the corresponding matrices. Work in
  polynomial coordinates before quotienting. For fixed
  dimensions one may use one common reference level for
  the profile slots by Short §1. Include the local
  observations at fixed levels used for the null spaces.
* Include the auxiliary P data of Functional. P is always
  at the fixed side $b$ of (3). Pair it with the numerical
  A bare parameter at side $d_i$ and depth $N$. Use the
  A columns and A subtraction for each probe. Pair (4)
  bounds its compensated denominator above and below.
  Use the small-support comparison of Functional §§2–3
  at the matched levels. These steps need (9), the
  equal microscopic sizes of cells, the fixed entrance
  conditions on the side in sites and the common bare
  parameters. They do not require a second fit at $b$.
* At fixed periods use the compactness in **square
  integral** of Limits §2 on each fixed output space.
  Keep these coefficient densities for a countable
  choice of profiles, levels, finite dimensions, word
  lengths and rational boxes and margins. Approximation
  in the indicated smooth norms and multilinearity then
  suffice for the other profiles. Use the analogous
  dense distribution tests of Volume and Functional.
  For the auxiliary observations in Equations (15)
  it suffices to keep the fixed centered tests. If
  retaining the measured extension (15b), use the
  rounding, fixed-grid incidence and variation argument
  of Joint limits §§1–4. Choose its retained level
  $t(N)$ on the common depths. The finitely many
  budgets of each stage there have common constants
  by (4), (9) and the fixed-level estimates. First
  increase $t_j$ for its tail error, then the cutoff
  onset at fixed $t_j$ for the other error. No rate
  of convergence of fitted data to a chosen limit
  enters either estimate. Individual incidence
  stabilization still need only hold eventually on
  each fixed graph. The limiting substitutions act
  on the convergent fixed-level densities. No dense
  sequence of bounded Borel arrays in supremum norm
  is used.
* The required convergent finite data
  include Grassmannian limits for the subspaces in the
  proof of Older. Their coordinates are bounded in the
  exterior projection representation. Choices that are
  needed only after passing to a limit, such as a complement
  of a limiting null space, can be made afterwards.
* Only after these choices take a period subsequence with
  the local limits and further data of Application. As
  in Older §4 one may refine the subsequences at either
  stage for the comparison maps. Their restrictions to
  the limiting quotients will be used. The fixed-period
  energies still have the values in (6). Conditions on a
  finite list of orders at a given stage persist on
  subsequences, so the countable lists use diagonal
  refinement.

The volume argument and Limits §§4–5 give actual local word
bounds at every fixed order. This includes the ordered
source prescription at coincidences of Limits §1. In
Older (10) the comparison of the two integrations uses
**separated** fields only. The reflection, algebra and
field arguments of Symmetry now apply with $e=0$. Their
use of the full-measure set was the selection in §6 there,
replaced by (4)–(7). The sector reconstruction and
Application (3)–(6) are consequently in this same limit.

### A common positive number

Take $\varphi$ exactly as in Pair (2), including
$\mathsf G_N v_+$ at the original reference and the
conversion of that vector by Older. With these fixed
profiles we may take
$$
       \gamma=\frac{c_{x,f,g}}{C_x b^8
                  \displaystyle\int_{[0,1]^4} f\,
                  \displaystyle\int_{[0,1]^4} g} .
 \tag{11}
$$
Here the integrals are in unit torus measure. The constants
are those in the lower pair and upper vacuum estimates
of Pair (4), taken for the interval $J$. We spell out
their uniformity. The support reserves, the small period,
the regular test of the occupied projection and the
column lower bounds in Pair depend on $x,f,g$ and the
original choices. The running estimates use the band
of Trajectory, including the uniform positive scalar-line
bounds, with $x_*$ comparable to $x$. In particular the
product cancellation in Pair (2) is at each finite fit.
It has no denominator given by a limiting value of a
two-point test at that $\delta$. The good-chart integral
in the proof of Pair (4) is over the same smaller set
in the rescaled coordinates, with a uniform lower bound
from that band. The estimates off it and on long lifts
use the same upper bounds for the step errors on the
whole band. Thus the constants can be used simultaneously.
This argument takes no infimum over merely pointwise
positive, unknown four-space constants.

By Functional, the separated equations act through the
A quotient also in P. Nonvanishing (2)–(10) transfers
the constant by first taking the two regulator limits at
each fixed short test and then shrinking the test on
interior levels. In this last step the error constant is
allowed to depend on the limit. This gives equality of
the A two-point constant and the P two-point constant.
The latter paired with the two profiles has size at least
$c_{x,f,g}/C_x$, with positive sign in the displayed
normalization. Dividing by the two physical integrals
gives (11). Radial (3) or Descent (5) in Application
gives $v_\lambda^2=\xi_\delta$. This proves (2).
Together with Application §3 it gives the stated
pointwise implication for the spectrum.

### Synchronizing countably many choices

For the third assertion we give a choice that avoids any
uniform convergence assumption on the family of marked
words. On the infinite set of depths from §3 choose one
free ultrafilter $\mathcal U$ containing its cofinite
filter. One may extend the cofinite filter to a maximal
proper filter by Zorn's lemma. We use it only for selecting
cluster points of numerical data at **fixed** periods.

For every $\delta\in J$ and each period select the limits
of the countable data just listed along $\mathcal U$. For
a bounded scalar use a closed disk containing the tail.
For compact matrix choices use their compact spaces.
For a fixed-level density take the compact metric closure
of its tail from Limits §2. If
a finite scalar or matrix such as an auxiliary solution
is needed before knowing its bound, choose a limit first
in the one-point compactification of its coordinate
space. Retain it as a finite value only after the
corresponding bound is proved. This convention is not
needed for the word evaluations, which are bounded at
fixed period. In taking such choices, fix representatives
for each finite evaluation once. One can include all the
coordinate choices of complements from subsets of a
fixed basis in Older §4, taking an arbitrary value when
a projection is undefined. When a choice is transverse
at the limit it is defined for the sufficiently late
indices used in that proof.

For any countable subset of the parameters all these
limits are attained by an ordinary common subsequence.
Enumerate the coordinates for those parameters and
periods. To choose the $j$th depth require error less
than $1/j$ in compatible metrics on the first $j$
compact factors, that the depth exceed the previous
one, and the first $j$ applicable finite onsets.
The intersection is in $\mathcal U$. Use also the
members of any prescribed countable list of sets
from $\mathcal U$, imposing the first $j$ of them
at that step. The selected ordinary sequence realizes
each coordinate limit. Once a fixed-period word limit
is known, any further choices of test approximations
are justified by the fixed-period bounds above.
Refinements for new compact data can equivalently
start with their $\mathcal U$ limits. The estimates
on $c_N$ in Older (12) on the selected tails put their
limits in the finite part of the compactification.
Thus, for each parameter the actual two limits have
ordinary subsequences as required in Application. This
synchronization uses neither a countable dense subset
of the couplings to infer a result on its complement,
nor a new state defined only on a product of Hilbert
spaces.

## 5. Taking a sequence of those limits

We detail the last assertion because a sequence of good
theories need not have a good limit merely by convergence
of individual correlation functions. In particular the
dimension of a space modulo null fields could drop.

**Choosing a period in each row.** Start with any sequence
of the choices in the last part of §4, at displacements
$\delta_j$. Pass to a subsequence with $\delta_j\to
\delta_\infty\in J$. Repeated choices at the same
displacement use the same fixed-period data. Use the
ordinary common cutoff subsequence for these countably
many displacements. Take the older and scheduled word
values in fixed polynomial bases, along with centered
versions and their separated tests. Include the bounded
finite data of the two integrations at each fixed level.
For the current use the normalized older vector of
Current §5, with its reflected partner. For the bilinear
keep the bounded matrix of Witness (15). Include the
equation subspaces of Equations (15).

These values at fixed order are bounded independently
of the row after the fixed-period cutoff limit and for
large enough sides. We recall the bounds used here.

* For the original integration, use (4), Volume §§3–4
  and Vacuum, Lemma 7. The bounds for separated local
  words depend on the deficit bound, with the original
  parameters fixed. The single-label transport at each
  fixed level and its inverse are bounded by the
  finite products there. The tail bound for the matrix
  of Witness (15) is uniform in volume.
* For the scheduled local words use (9) and Limits
  §§4–5. For any specified compact support, field
  dimensions, number of arguments and positive margins,
  the orders of the larger norms are fixed and the
  constants in Integration (3) are common. The level-zero
  lower bound used in the filled torus estimate has a
  common exponent by (9). The physical conversion (1)
  of Products uses the same reference levels, $t_r,h_r$
  and spacings. The remaining powers of $2/\sqrt{x_*}$
  and their reciprocals are bounded. Thus the seminorm
  orders and constants for smooth local tests are common.
  The tests at fixed joint levels in the proof of
  Equations use Joint limits with the same finite
  choices. In the volume diagonal for auxiliary
  tests use separability in local $L^1$ and the
  uniform bound in Joint volume §3. Its limiting
  substitution argument applies on each fixed list.
  The two-sided estimates on P
  use the fixed side of (3).
* All the subspaces at a fixed order lie in a fixed
  finite-dimensional space. Use their orthogonal
  projections, with any one Euclidean coordinate norm.
  If a limit has required auxiliary finite data at a
  later step, include their bounded coordinates or the
  compactified choices of §4. Bounds such as (9) are
  used only beyond the delay for the period in question.

By a diagonal choice we may assume the listed four-space
coordinates converge on a countable dense family. For
each $j$ select a period from the subsequence for the
$j$th theory, strictly larger than the previous one,
for which the first $j$ fixed-period **cutoff limits**
differ from their four-space values in that row by
less than $1/j$. For subspaces use projection distances.
There is no requirement on the approximation to the
four-space values at one finite cutoff. Along these
periods we thus have one iterated limit of the stated
data with the displacement $\delta_j$ assigned to its
period. For distributions use the common test bounds
to extend convergence. Any additional extractions
of fixed-level data do not change these limits.

**Applicability at varying displacement.** We now check the
scope of the iterated argument at these chosen periods.
The only inter-period coupling selection in Application
§1, through the older vacuum recursion, has already
yielded (7) for each of the fixed-period limits. There
is no shifted-period identity asserted between two
rows with different displacement. Vacuum, Lemma 7
uses precisely this type of sequence with bounded
deficits after the original integrations. Thus the older
algebra and normalization apply at the limit and $e=0$.
For the higher construction the following facts are
important.

1. Reflection inequalities, algebraic identities,
   current cutoffs, contact expansions, field equations
   and changes of side in Common are all carried out at
   one bare fit. Reflected copies in a single torus use
   the same parameters. The bounds of §3 are simultaneous,
   and (8) gives a single set of interior levels in Short.
   All positions of these levels in the bare sequence
   can be retained for the countable family. The limiting
   factors depending explicitly on $x_*$ use
   $x+\delta_\infty$.
2. In passing to four-space in Limits §§4–5 one uses
   the fixed-box bounds, margin approximations and
   convergence in the fixed coordinates. The same is
   true for Short, Theorems 1–2. In particular in its
   uniform estimates one first keeps any one interior
   level $q$ fixed. The local error bounds at that level
   hold at every chosen period. The subsequent free
   comparison as $q$ increases uses (1)–(2) of Short
   on the common schedule. No rate of convergence of
   $\delta_j$ relative to $a_q$ is needed.
3. For Equations (15), the upper bound on the number
   of independent fields uses the finite equations,
   their small errors at fixed period and the bounded
   limiting tests. For the reverse bound the free
   comparison of the preceding item applies. Thus the
   limiting null space again has the dimension of
   $\mathcal N^0$ in **every** filtered order. Its
   defining equations are limits of the finite ones.
   This also gives convergence of the null spaces in the
   rows. Indeed the kernel in each row is the iterated
   limit in (15), which was included in the diagonal
   above. Alternatively any limit of vectors in the
   kernels is null by convergence of all separated tests,
   and the dimensions now agree.
4. To apply Older, first use its Lemma 1 at the limit
   in item 3. The fixed-ratio lower bound of its
   Theorem 1, the raw comparison and (9) there still
   use one original integral in each box. Pick a
   complement of the limiting second null space
   containing $V_{w_0}$, as in Older (7). It remains
   transverse on the selected tails. The positive
   detecting tests in Older (12) are chosen in this
   limit and remain positive eventually at the selected
   periods. Therefore its proof bounds the coefficients
   $c_N$ beyond the depth onset at each such period.
   The residual term $C_d a_N^{1/20}$ is sent to zero
   there. This gives Older (10) and the onto comparison
   at the limit, including (1)–(2) of Matching on the
   lowest weights. No bound on a projection in a pure
   sector has been used.
5. Generation, Theorem 2 and Symmetry use the resulting
   local hierarchy, free comparisons, finite data and
   older zero energy on this same sequence. In particular
   (2) of Symmetry is obtained from local current and
   rotation shells in the limit. Its derivation is
   unchanged by the choice of the outer sequence.
   Thus (5) and Theorem 3(c) of Symmetry hold there.
   This gives the same representation multiplicities,
   plus the two chiralities and the anomaly in Algebra.
   These are the inputs from the limit needed to
   control finite-dimensional inverses.

For additional precision about the comparison in item 4,
one can keep at the cutoffs the subspace
$$
    \mathcal B_{d,N}
        =\{(V,V_N(V)+n):V\in\mathcal V^1,\ n\in\mathcal N_{d,N}\}
                     \subset\mathcal V^1\oplus\mathcal V^2 .
 \tag{12}
$$
Use the linear map of Older, Lemma 2 with the same fixed
finite choices throughout. The superscripts on the two
coordinate spaces identify the integrations. Include
(12) among the Grassmannian coordinates. In a transverse
chart (12) is the graph of $c_N$ with the vertical
null space added, by Older (7). Its dimension is the
dimension of the first coordinate space plus the common
dimension of the vertical subspace. Once $c_N$ has a
bounded convergent subsequence, its limit in this chart
is determined by the limiting subspace, with no ambiguity
from another complement. In particular the diagonal
comparison actually agrees, in the quotient, with the
limit of the comparisons in the rows. In detail, at each
row the limit of (12) is the graph modulo its null space
by Older (7)–(12). At the diagonal limit it has that same
property by item 4. On a neighborhood of this graph,
projection along the vertical null space onto the fixed
complement and inversion of the first coordinate on
the remaining graph are continuous matrix operations.
This proves the assertion. It also ensures convergence
of the images of the older normalized current and
bilinear. The one-dimensional chiral line in (2) has
thus kept its specified normalization.

These arguments establish the third assertion. They
supply limits for compactness arguments. They do not
identify these auxiliary limits with limits taken at
the *constant* displacement $\delta_\infty$, or establish
uniqueness or continuity of the physical state as a
function of coupling. The theorem retains the analytic
inputs of the cited papers. In particular it does not
turn a conditional gap implication into an unconditional
one by changing its set of parameters.

## Finite controls

Run the [companion](check_gap_common_interval_dec28.py) with
`python3 -I -B -W error check_gap_common_interval_dec28.py`.
The 44,445 rational and integer checks in 36 groups exercise
the side choices, scalar and radius arithmetic, sign tests,
nested progressions with margins, simultaneous finite
approximations, pair normalization and quotient coordinates.
In the graph example a null column grows like $n^4$. A
different chart becomes singular although the graph has a
limit. The examples do not test analytic estimates, physical
normalization, or existence of the infinite limits.

## Input revisions

Each entry is a Git blob at the input commit. The references
include their stated construction hypotheses.

| Source | Use | Blob |
|---|---|---|
| [Denominator](gap_physical_denominator_dec28.md) | (1)–(2) | d5aeeebabf793fadaf2c328a70f33c931391fe7c |
| [Fit](gap_local_ward_dec28.md) | (1)–(4), (12) | cd3d2dca966ec5950d603c764e57523a4cd6c32f |
| [Slope](gap_bare_slope_dec28.md) | (1) | 03fa0dfae9798b8c6631d41e75ef25c4f86a0365 |
| [Rate](gap_energy_rate_dec28.md) | §§1, 5 | 7ed3130f15e45e01cc9e7a3d6e0d39f6b8871b06 |
| [Uniform energy](gap_uniform_vacuum_dec28.md) | (1) | 68c1372ead8fa6d32071968b579280b0883e4f4c |
| [Trajectory](../overlap_adjoint_20261205/overlap_occupied_trajectory_dec24.md) | (1)–(9) | 861e6c03a5bd8857304e336f339076d1115f7b58 |
| [Target](../overlap_adjoint_20261205/overlap_division_target_dec24.md) | §§1–3 | 6936a3f4221a396b3ca9ba879d862c113940fb99 |
| [Hierarchy](../overlap_adjoint_20261205/overlap_antiperiodic_hierarchy_dec25.md) | (1), §§1–4 | d952bce1348f10fc89a440d6ccea41c82a26e0b8 |
| [Ward](../overlap_adjoint_20261205/overlap_antiperiodic_ward_dec25.md) | §§1, 4 | 6ef50c5fd45efc5c925354a156d48a4df93dede7 |
| [Original](../overlap_adjoint_20261205/overlap_antiperiodic_common_dec25.md) | §§1–4 | 7b906167516995dad0b39bbe0d74309ae5ea4eb4 |
| [Volume](../overlap_adjoint_20261205/overlap_antiperiodic_volume_dec25.md) | §§3–4 | d0b834d5678f515f8feec873a7cf4d8c76e14f85 |
| [Trace](../overlap_adjoint_20261205/overlap_trace_action_dec26.md) | §1 and Theorem 2 | 284a9a4bed0cebab61dec2d7a4937ac08386d964 |
| [Vacuum](../overlap_adjoint_20261205/overlap_vacuum_energy_zero_dec26.md) | (13), §§5–7 | d87fb1310b7d3b671f2ba9de82f79f0a4be96c0a |
| [Integration](../overlap_adjoint_20261205/overlap_schedule_step_dec26.md) | §1 and (8)–(10) | 6733e4b85872a5f19ef58c725d7b51242c4d2bd8 |
| [Common](../overlap_adjoint_20261205/overlap_schedule_common_dec26.md) | (1)–(13) | c07cdcd69795530093b3566ba10ce8640ca61923 |
| [Products](../overlap_adjoint_20261205/overlap_schedule_products_dec26.md) | §1 | 6e9b4c707fe61b3e652d119cd70eb058fc749b41 |
| [Limits](../overlap_adjoint_20261205/overlap_schedule_limits_dec26.md) | §§1–2, 4–5 | 6cb1cb6755310124994ad9b99596bf95b2c66336 |
| [Short](../overlap_adjoint_20261205/overlap_schedule_short_distance_dec26.md) | §§1–3, 7 | 405ee400d23b32b4ea4bdf69bd671c8a1e94a5e2 |
| [Older](../overlap_adjoint_20261205/overlap_schedule_older_fields_dec26.md) | §§1, 4–5 | 9619a59c52f07cfea9d24405b46bfa1a675e0575 |
| [Symmetry](../overlap_adjoint_20261205/overlap_schedule_symmetry_dec26.md) | §§1, 6 | 3d37f7dc1b91786a7556e9a66f32785911267f97 |
| [Pair](gap_twisted_pair_dec27.md) | (1)–(4), §§2–5 | 0f4334c04f2629329b591f6da73ff810f4751549 |
| [Functional](gap_periodic_functional_dec27.md) | §§1–5 | 5b97cfa598c48f5c59d61b9f3732494cbe89a2e7 |
| [Nonvanishing](gap_nonvanishing_dec27.md) | (1)–(11) | db9b5c803b8e8a260c570a14ef044d43b34a7564 |
| [Application](../overlap_adjoint_20261205/overlap_gap_application_dec27.md) | §§1–3, (2)–(7) | 73c0755ff6ccb44c5aed0196ce2dcff814558b8f |
| [Radial](gap_radial_subtraction_dec28.md) | (3)–(4), §4 | 7b09b8dcadf9988dbcaa1fb77e772b759b33d373 |
| [Sectors](../overlap_adjoint_20261205/overlap_schedule_sectors_dec26.md) | Theorems 3–4 | 6796a9758621aeedf3eb7ae0f3dc992f681d19de |
| [Joint limits](../overlap_adjoint_20261205/overlap_joint_schedule_limits_dec26.md) | §§1–4 | 61cffc261002b5877ff8a6035100c614e8fbff8b |
| [Joint volume](../overlap_adjoint_20261205/overlap_joint_schedule_volume_dec26.md) | §§2–3, (2)–(3) | 48faa6d0fc2eb97759fbc6e3de2f1ade5411e5a2 |
| [Equations](../overlap_adjoint_20261205/overlap_schedule_field_equations_dec26.md) | §3, (15) | 674823e519b703f01a1f50f78ac91f3258a65b38 |
| [Matching](../overlap_adjoint_20261205/overlap_current_comparison_matching_dec26.md) | (1)–(2) | 9c23f465cfcad44dbf2c060a7dcee0ae5415b5a1 |
| [Generation](../overlap_adjoint_20261205/overlap_schedule_generation_dec26.md) | Theorem 2 and Corollary 2 | 702d2bc52d65bc6a58f90f4540b00a5fa5a1c3b1 |
| [Algebra](../overlap_adjoint_20261205/overlap_supercharge_algebra_dec25.md) | (13)–(18), Theorem 3 | 5d6e73239bb2937d3225e85794f27910c7446791 |
| [Witness](../overlap_adjoint_20261205/overlap_running_witness_dec25.md) | (15)–(16) | fc25eb5e0e1942bc56f8295f3e91f6762e24fed1 |
| [Current](../overlap_adjoint_20261205/overlap_supercurrent_separated_dec25.md) | (15)–(17) | c7243f773b7215c5e43a3654569860108ad099b8 |

Signed by OpenAI Codex GPT-6 /root under Li Botao, 28 December 2026 UTC.
