# From the original cells to a limit away from contact

This argument uses positivity for the original magnetic four-slot cell
law. It does not require that the mass of the uncut pair divided by the
vacuum stay bounded. The compactness argument is unconditional. The
identification as a constant density on separated periodic products
uses local translations and one bounded nonnegative measurement of positive profile mass.

## 1. The exact functional

Write $B=[0,1]^4$, $X=B^2$ and
$O=\{(x,y):x-y\notin\mathbb Z^4\}$. The test space on the compact box
is real. We also use $O$ in the covering space $\mathbb R^8$ where
specified. Two points on opposite faces can be contacts.

Let $L=F.\mathrm{fixed}(I(i),j)$ and $V_L$ be the original unnormalized
vacuum integral. For one continuous $h$ on $X$, [Amounts](Amounts.lean)
defines the positive, exchange-invariant functional

$$
 A_L(h)=\frac{L.\mathrm{mass}^2}{V_L}
   \sum_{r,s} h(x_r,x_s)\, C_L(r,s).
$$

Here $r,s$ run over the original site and color indices and $C_L$ is
the integral of `pairCell`. This includes $r=s$ and equal positions
with different colors. The factor $L.\mathrm{mass}^2$ covers both
sources. For a product $f\otimes g$, even side gives exactly
`normalizedMass L f g`, embedded in $\mathbb C$. The signed version
follows directly from
[`source_cells`](../overlap_adjoint_20261205/MagneticSector/PairPartition.lean)
and [`normalized_mass`](../overlap_adjoint_20261205/MagneticFine/FineQuotient.lean).
[`on_stages`](../overlap_adjoint_20261205/MagneticSector/PairSelection.lean) supplies
eventual strict positivity of the fine vacuum and uncut column.
The occurrence of zero denominators at earlier stages in totalized
real division has no influence on the conclusions.
For $h\ge0$, `weighed` is an actual nonnegative finite `Column` whose
integral divided by $V_L$ is $A_L(h)$.

## 2. Compactification, in the prescribed order

[Chord](Chord.lean), [Windows](Windows.lean) and [Away](Away.lean) use

$$
 d(x,y)=\sum_{i=1}^4 |e^{2\pi \mathrm{i} x_i}-e^{2\pi \mathrm{i} y_i}|^2,\quad
 W_n=\max(0,\min(1,nd-1)),\quad H_n=W_{n+1}-W_n.
$$

The eight real coordinate functions distinguish exactly the distinct
periodic sites. We have $W_0=0$, $0\le H_n\le1$,
$H_n W_{2(n+1)}=H_n$ and $\sum_{j<n}H_j=W_n$. Each window has closed
support in $O$. A continuous $h$ has closed support in $O$ if and only
if $W_nh=h$ for some $n$. Indeed the continuous $d$ has a positive
minimum on every nonempty compact subset of $O$. The identity then
holds for all later $n$. It applies to $f\otimes g$ whenever the
product of the closed supports upstairs lies in $O$.

For each $n$ fix any $b_n>0$ before selection. In
[Inner](Inner.lean) the normalized functional

$$
 T_{L,n}(h)=\frac{A_L(H_n h)}{b_n+A_L(H_n)}
$$

belongs to the *unit* weak dual ball. The proof uses positivity and
$|A_L(H_nh)|\le\|h\|_\infty A_L(H_n)$. Also
$1-T_{L,n}(1)=b_n/(b_n+A_L(H_n))$. No shell bound is used.

[Joint](Joint.lean) applies the original
[ordered extraction](../overlap_adjoint_20261205/MagneticTest/SharedExtract.lean)
to the product of the compact uncut sector space with countably many
such weak dual balls. The dual ball is compact and first countable by
[PairCompact](../overlap_adjoint_20261205/MagneticSector/PairCompact.lean).
The cutoff subsequence $\phi$ is common to all periods and all windows.
After these limits the period subsequence $\psi$ is chosen for all
windows simultaneously. Write $t=(i,j)$ and
$L_t=F.\mathrm{fixed}(I(\psi(i)),\phi(j))$. A statement eventually
in `inOrder` holds for all sufficiently large $i$ and, for each such
$i$, all sufficiently large $j$. The lower bound on $j$ may depend
on $i$. Convergence on this filter follows from the two nested limits.

This refinement preserves every prior limit on these indices.
[Choice](Choice.lean) retains exactly the physical and periodic spacing,
bare gauge coupling, running factors and common vacuum compensation
per terminal site from
[SharedBoxes](../overlap_adjoint_20261205/MagneticTest/SharedBoxes.lean).
For strictly increasing $I$, the spacing tends to zero and the
physical side $3^{I(\psi(i))}$ tends to infinity.

## 3. The two possibilities

Let $T_n$ be the limiting functional. Each has a finite positive
representing measure $\nu_n$ by
[PairRadon](../overlap_adjoint_20261205/MagneticSector/PairRadon.lean).
No claim of unit mass is made for these measures in general.

* If $T_n(1)<1$ for every $n$, define
  $\mu_n=b_n\nu_n/(1-T_n(1))$ and $\mu=\sum_n\mu_n$.
  [Pieces](Pieces.lean) shows $A_{L_t}(H_n h)\to\int h\,d\mu_n$.
  For a separated $h$ the terms $H_nh$ eventually vanish identically.
  Applying the same fact to $|h|$ proves $h=0$ almost everywhere
  for all the later $\mu_n$. Thus the countable sum integrates $h$
  absolutely, and the computation reduces to a finite telescoping
  sum. This proves $A_{L_t}(h)\to\int h\,d\mu$ in
  [Locally](Locally.lean). Each $\mu_n$ lives almost everywhere where
  $W_{2(n+1)}=1$, so $\mu(X\setminus O)=0$. The sets $W_n=1$ have
  finite mass and cover $O$. Every compact subset of $O$ lies in one
  of them. Symmetry passes to every separated continuous test.
* If $T_n(1)=1$ for any fixed $n$, then $A_{L_t}(H_n)\to+\infty$
  by the exact formula for the missing fraction. Since
  $T_n(W_{2(n+1)})=1$, the probability measure $\nu_n$ has positive
  mass in $O$. For each requested $\rho>0$,
  [`pair_detection`](../overlap_adjoint_20261205/MagneticSector/PairSupport.lean)
  finds a product $h$ of nonnegative periodic smooth bumps of common
  radius below $\min(\rho,1/2)$ with separated supports and $T_n(h)>0$.
  The centers and radius are fixed before taking $t$ to the limit.
  Then $A_{L_t}(h)\ge A_{L_t}(H_nh)\to+\infty$.
  This is [Escape](Escape.lean).

In particular the finite case is equivalent on this selection to
having, for each window separately, a finite upper bound arbitrarily
far along the indices. It is also equivalent to the absence of any
diverging separated bump pair below one fixed positive radius.
The cofinal subsets need not intersect. See [Tight](Tight.lean) and
[Alternative](Alternative.lean). If one separated test has positive
signal, [Detection](Detection.lean) finds positive limiting bump pairs
at arbitrarily small radii. No nonzero *uniform* bound in the radius
is needed.

A finite illustration in [test_separated.py](test_separated.py) puts
mass $N^9$ at contact and $N^5$ at chord square $1/N$, with two fixed
off-contact atoms. Even the first moment of $d$ diverges. Every fixed
continuous test supported away from contact eventually ignores both
moving and coincident masses. This example illustrates why the
hypotheses differ. It makes no assertion about the physical cell law.

## 4. Local translations rule out escape with one bounded pair

Use a nonempty filter $\mathcal D\le\mathrm{inOrder}$, for example
restriction to a cofinal set where a reverse estimate holds. For
$m\ge0$, set $n=m+3$. For $z=(x,y)$ let $T_t^m(z)$ be the real
original reading of the two periodic `meshCell` profiles centered at
$x,y$. They have common physical mass $V_m=S.\mathrm{period}^4 n^{-4}$
and resolve the constant function, by
[MeshPartition](../overlap_adjoint_20261205/MagneticTest/MeshPartition.lean).

The hypothesis `translations` in [Drift](Drift.lean) asks that each
$z\in O$ upstairs have a neighborhood $U$ such that, for all late
$m$ and every $w\in U$,
$T_t^m(w)-T_t^m(z)\to0$ on $\mathcal D$. For each such $m,w$ this
is a separate statement about the fine lattice. No prescribed
center reading or bound uniform in $m$ is needed.

Fix a reference center $z_*$ in $O$. The predicate that, for all
late $m$, the difference with $z_*$ tends to zero is locally constant
on $O$. This follows from addition and reversal of differences.
The set is connected by
[CoverPair](../overlap_adjoint_20261205/MagneticGrid/CoverPair.lean), so the predicate
holds everywhere. Finite subcovers in [Near](Near.lean) give a common
mesh threshold on each compact subset. This argument never takes a
uniform limit in the moving center.

For a pair $A=(f,g)$ of nonnegative continuous periodic profiles with
separated closed supports, take the lower and upper mesh interpolants
from [MeshSample](../overlap_adjoint_20261205/MagneticTest/MeshSample.lean).
Denote their original readings by $A_t^-,A_t^+$ and the corresponding
products of physical masses by $a_m^-,a_m^+$. Positivity gives
$A_t^-\le A_t\le A_t^+$. Both $a_m^\pm$ tend to the actual mass
product $a$. By [Compacts](Compacts.lean), the active centers for
either interpolation lie eventually in one compact subset of $O$.
For each such *fixed* mesh, bilinearity and finite sums give

$$
 A_t^\pm-a_m^\pm T_t^m(z_*)/V_m^2\longrightarrow0
 \qquad(t\to\mathcal D).
$$

The center reading need not converge. [Cancel](Cancel.lean) and
[Cross](Cross.lean) eliminate it. For a second nonnegative pair $B$,

$$
 A_t b_m^- - B_t a_m^+
 \le A_t^+ b_m^- - B_t^- a_m^+
 \longrightarrow 0 .
$$

If $B_t\le C$ eventually on $\mathcal D$ and $b>0$, fix a late mesh
with $b_m^->0$. Then $A_t\le (1+C a_m^+)/b_m^-$ eventually on that
filter. This contradicts divergence along the full selection for
*any* witness from §3. Thus all separated limits exist along the
original selection. Passing first to $\mathcal D$, then to the mesh
limit, gives $A_\infty b\le B_\infty a$. Interchanging the two tests
gives equality, including zero mass products. The result applies to
every pair of positive tests. The [signed extension](Signs.lean) uses
the positive and negative half-profiles of each argument and exact
complex bilinearity on the original raw columns.

[Holding](Holding.lean) and [ProductLaw](ProductLaw.lean) consequently
identify the constant using any positive-mass winding pair. The
normalization agrees with `profiles` by
[MeshAnchor](../overlap_adjoint_20261205/MagneticTest/MeshAnchor.lean). The equality
for product tests concerns periodic profiles. We do not identify
nonperiodic values on opposite faces of the closed coordinate box.

## 5. What has to be estimated on the fine theory

There is a concrete sufficient infinitesimal criterion.
Move both centers from $x$ to $y$ on their straight line, with
parameter $r\in[0,1]$. Write the two translated profiles as $f_r,g_r$.
[Variation](Variation.lean), [Sliding](Sliding.lean) and
[Infinitesimal](Infinitesimal.lean) prove on the original finite law

$$
 \partial_r T_t^m =
 \Re\{\operatorname{normalizedMass}_t(\dot f_r,g_r)
       +\operatorname{normalizedMass}_t(f_r,\dot g_r)\}.
$$

The derivative of a slot is the spatial derivative on $x_i-y_i$,
with the sign from translation. This calculation differentiates a
finite sum over the exact cells. No derivative is passed through a
massless inverse or a regulator limit. The derivative has support
inside the closed support of its own slot. [Radius](Radius.lean)
and [Clearance](Clearance.lean) prove for every separated center,
a sufficiently small neighborhood and every sufficiently fine mesh
that the **entire path**, with both differentiated tests, stays
off periodic contact. The support proof lifts to distance at most
$2/n$ and uses openness of the complement of the integer differences.

[Directions](Directions.lean) asks for the integral of the absolute
value of the displayed sum to tend to zero along $\mathcal D$ on
these fixed paths. It allows signed cancellation between the two
insertions and variation concentrated in small portions of the path.
The fundamental theorem of calculus then gives `translations`.

For selection *before* a limit, take a set $G(i,j)$ of successful
period and cutoff indices. For every $n$ suppose arbitrarily large
$j$ work for all $i\le n$ simultaneously. [Diagonal](Diagonal.lean)
chooses a strictly increasing $q(j)$ working through the first $j$
periods. [Admission](Admission.lean) refines $q$ by the common
compact extraction. At each selected period, all sufficiently late
selected cutoffs lie in $G$. It suffices to prove the derivative
estimate on `inOrder` restricted to $G$. The precise forward and
reverse data needed there are `SamePair`. See
[`from_finite_families`](Complete.lean). Success separately on
unrelated cofinal sequences for each period would not justify a
common cutoff.

## 6. Neutral comparison

Let $c$ be the common real coefficient. [Residuals](Residuals.lean)
uses the pinned moving probes and shell identities. For every rotation
and every positive error it suffices, for all late contact indices,
to have one separated signed pair of unit mass whose readings are
within that error of $\xi+m(u_g)$ arbitrarily far along the selected
stages. The pair may depend on the contact index. The signed limit
gives $c-\xi-m(u_g)\to0$. The common and rotated comparisons imply
$u_g-\mathrm{act}_g(d)\to0$ by uniqueness of the moving probes.

The Ward residual is evaluated on the actual rotated contact. Its
sum with the rotated comparison error minus the chiral reading
is exactly a test of $q(\mathrm{act}_g(d))$. These three errors tend
to zero. Moving-probe stability gives closedness in the limit, even
for unbounded $d$. [ScalarRead](ScalarRead.lean) now applies the
pinned `NeutralRing.local_constant` with `periodic_variation`.
Thus $c=\xi$. An operator error tending to zero on each fixed
vector alone would give no such estimate on a moving contact.

[Neutral](Neutral.lean) inserts the prices from
[the column estimates](columns.md). [Gap](Gap.lean) uses the field
and spectral argument of
[MeshGap](../overlap_adjoint_20261205/MagneticTest/MeshGap.lean) with this new scalar
supplier. The physical compact fields, vacuum-square identification
and all other continuum hypotheses displayed there must still be
constructed on the actual common theory.
