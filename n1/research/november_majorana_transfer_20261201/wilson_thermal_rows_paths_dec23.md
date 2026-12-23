# Signed suppression on a private end of a Wilson path

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270).
Wilson–Majorana C14, C18 and D02. Li Botao, operator.
OpenAI Codex GPT-6 /root, 23 December 2026 UTC.
Use [the regulator and tag conventions](wilson_thermal_rows_target_dec23.md)
at **24237787ff5b35eedce4426c3e2af605049f2a08**.
Put $B=\lceil\beta^6\rceil$.

## 1. No condition on turns

Take a product of $p$ unit site rows with deterministic
coefficients and $n$ entries of nondecreasing adjoint paths
in a fixed physical box, with repetitions and overlaps allowed.
Entries of inverse paths are permitted by reversing the word.
Use at most $n$ trunks before any splits in this paragraph.
Suppose $h$ of the paths have designated intervals of $B$
successive bonds each, all traversed once and used by no
other path. Keep also disjoint straight segments in nonzero
doubled spins $k_e$, lengths $L_e$ less than the corresponding
period, with bonds unused in the rest of the insertion.
Allow other monotone entries in doubled spins $l$ independent
of all designated bonds. They may have deterministic compact
matrices substituted on unselected bonds as in
[strips (1)](wilson_cell_strips_dec22.md),
blob **8b1b08810f3ba71ff450245649eeb9fdb91e2af6**.
All entries are between unit vectors. For the signed integral
of this product $\mathcal O$,
$$
 \boxed{\displaystyle
 \frac{|I[\mathcal O]|}{Z_1}
 \le 2 C^{p+n}
  \prod_{\rm other\ entries}(1+l)^2
  \prod_{\rm segments}(1+k_e)^2\,
  \exp\left[-c\beta^2 h-
                   \frac c\beta\sum_{e\ {\rm segments}} k_e L_e\right].} \tag{1}
$$
Here the designated intervals are part of the $n$ adjoint
entries. No dimension cost occurs per turn.

For each designated interval count its $t,x$ bonds together.
If there are at least $\beta^3$ of them, mark the whole
interval for the two real transfer estimates. Otherwise
the remaining bonds split into at most $1+\beta^3$ consecutive
pieces in $y,z$ at fixed $t,x$. Choose one of length at least
$(B-\beta^3)/(1+\beta^3)\ge\beta^3/3$. Mark only this piece
for the continued estimate. Cutting at the two ends of a
chosen piece and summing the two adjoint indices costs at
most nine. The exterior paths, even with many intersections
elsewhere, are still monotone.

In the real transfer of [strips §1](wilson_cell_strips_dec22.md)
in either $t$ or $x$, a marked crossing in that direction
carries a separate nontrivial slot at its own bond. The
static trace bound of [cylinder (2)](wilson_cylinder_transport_dec22.md)
therefore pays the sum of the doubled spins of all such
crossings, together with the selected straight crossings.
Indeed decompose only the remaining tensor products at each
other bond. Their sum of multiplicities times dimensions
is their tensor dimension. The carried cut dimension to
power $1/M$ for transfer length $M$ costs at most a single
dimension per monotone path over the circle. This is the
unbroken matrix estimate of strips §1. It applies even if a
marked interval crosses many occupied slices. No cut
decomposition across successive turns is used.

For the continued estimate use exactly the two halves of
[continued kernels (2)–(4)](wilson_holonomy_halves_dec20.md),
blob **2874f7bb66d4e43911922641c0cf020a94342e8f**,
with $x$ the perpendicular axis. In addition to all selected
straight $y,z$ pieces, displace the marked planar pieces.
Here are the details extending that argument to a bent piece.

* After cutting at both ends as above, treat the chosen planar
  piece as a separate word between two fixed indices. Start
  its prefix at the identity **at the beginning of the piece**.
  Thus $P_e$ is the product strictly before bond $e$ within
  this piece alone. The path from the cell corner to the cut
  stays outside the substitution and the coherent resolution.
  Use the same generator $X$ on the cut word and the substitution
  $V_e(z)=P_e^{-1} e^{z u_e X} P_e V_e$.
  Each selected bond occurs once, and distinct words have
  disjoint bonds. The substitution is triangular in their
  respective orders, with probability Haar unchanged at real
  $z$. Multiplying the new word gives the old one preceded
  by $\exp(z X\sum_e u_e)$, with the sum over its bonds.
  Every prefix is on the **same $x$ slice**. Thus the
  coherent resolution of [paths §2](wilson_holonomy_paths_dec21.md)
  produces the factor
  $(1+k)\exp(-k\kappa L/\beta)$ for doubled spin $k$ and
  length $L$ at $z=\mathrm i$, $u_e=\kappa/\beta$.
  This includes $k=2$ for a marked planar piece.
* In each kinetic plaquette ratio the two prefixes at its two
  time endpoints remain at the same $x$ coordinate as that
  plaquette. The real argument has real half trace, and
  the second derivative bound of continued kernels (3)
  still costs $2e^2 u_e^2$ for the deviation of its real
  part. The transfer in $x$ of the entire modified trace
  thus has only scalar slice multiplications besides the
  real weight, including the temporal characters. Its positive
  trace uses $Z_2$. The middle spatial estimate (4) depends
  only on bounded incidence of the selected bonds and the
  individual shifts. Neither estimate uses their collinearity.
  In particular the two endpoints of a plaquette may be
  displaced simultaneously. All these continuations use the
  original compact links inside the prefixes.

After taking the roots the log cost beyond the dimensions
is at most $C\kappa^2/\beta$ per displaced bond. The
continued estimate retains the real slot dimensions at
undisplaced cuts, dropping any gain there. Take $\kappa$
fixed sufficiently small. The geometric mean with the
two real estimates pays a fixed multiple of $1/\beta$
per marked crossing in $t,x$ or marked planar bond,
and per unit of weighted straight length. Use the physical
divisor just once by $Z_2/Z_1\le2$. This proves (1).

## 2. A uniform price for observing edges that meet the paths

Observe any list of at most $N^{B_0}$ distinct positive
terminal edges $W$ of the finest prescribed grid, for
fixed $B_0$. Write $\mathcal I$ for the density of a reading
in units of $Z_1$ relative to product probability Haar on
these variables. Each edge has length $u_{\min}$ bounded
below by a fixed multiple of $b$. The rest of the gauge and
fermion variables are integrated. Use
[the Fourier norm (1)](wilson_spacetime_forest_dec22.md),
blob **d90de782b464879a31b0d82470380e1d4d6e1453**,
$$
 \mathcal A_s(H)=\sum_{l\ {\rm spin\ lists}}
      \prod_{e\ {\rm edges}} (1+l_e)^{1+s}
      \sum_{i,j'\ {\rm matrix\ entries}}
       \left|\int H(W)
         \prod_{e\ {\rm edges}}\overline{D_{l_e}(W_e)_{i_e j'_e}}
                                                      \,dW\right|,
$$
with fixed nonnegative integer $s$. In this expression the
inner sum belongs to the same list $l$. Use absolute value
for no observations. There are constants $C,D$ independent
of $n,p,h$ such that for the first $p+n$ factors in §1,
if the $h$ designated intervals also avoid the observed bonds,
$$
 \boxed{\displaystyle
 \mathcal A_s(\mathcal I[\mathcal O])
          \le C^{1+n+p}(1+n)^D e^{-c\beta^2 h}.}                    \tag{2}
$$
The same proof permits one private straight segment of
length $J$ in a carrier, instead of a designated interval,
at the cost $C e^{-cJ/\beta}$ in place of its suppression.
Split this carrier just at its ends in (1).

All but a fixed number of observed edges are outside an
enlarged support box. For these use the free whole edge
in (1) for nonzero spin. Counting the entries and weights
adds at most a factor
$(1+C_s e^{-c b/\beta})^{N^{B_0}}$ by summing the spins.
For each remaining edge a carrier meets its bonds in at
most one consecutive part. Indeed leaving its transverse
coordinates precludes returning to them by monotonicity in
the lift. Split at the endpoints of all such parts. There
is a piece of length $J\ge u_{\min}/(2n+1)$ used either
completely or not at all by each carrier. This choice is made
once for the given paths.

Use [the independent Haar expansion (2)](wilson_cell_strips_dec22.md)
on this piece for the product of the observed entry with
all carriers, also retaining the constant term. The new
integration variable replaces the piece everywhere in
the insertion. The actual product enters separately in
doubled spin $r\ge(l-2n)_+$ by the tensor rule, where
$l$ is the observed label. The constant term has $r=0$.
The bound for the sum over $l,r$ including observation
weights, entries and dimensions is at most
$$
    \sum_{l\ge0\ {\rm observed\ spins}}(1+l)^{5+s}
       \sum_{\substack{r\ge(l-2n)_+\\{\rm segment\ spins}}}
                             (1+r)^5 e^{-crJ/\beta}
                \le C_s(1+n)^{D_s}.
$$
Indeed sum over $l\le r+2n$ first. If $J\ge\beta$, the
remaining geometric series with polynomial weights gives
the assertion. Otherwise $\beta\le C(1+n)$ eventually,
since $u_{\min}\le (2n+1)J$ and $u_{\min}\ge\beta^2$.
Use $J\ge1$ in that case. Different observed edges are
bond disjoint. Each new unitary can be placed on one bond
with identities on the others in a carrier. Thus all the
estimates apply jointly with (1), retaining a bounded
power of $1+n$ for the finitely many nearby edges. The
proof gives (2), without a fixed power of $\beta$ even
on the nearby edges.

In particular if $H_\emptyset$ is the vacuum density, all
nonzero labels have a free whole edge and
$$
 \mathcal A_s(H_\emptyset-1)\le
                   C[(1+C_s e^{-c b/\beta})^{N^{B_0}}-1].
$$
By [multiplication and inversion §2](wilson_cell_contact_dec22.md),
blob **93e466628d1026cd67f595fbfc052c233607073e**,
the norm is submultiplicative and dominates the supremum.
In particular $H_\emptyset$ is strictly positive eventually
with inverse of norm at most two. This statement concerns
the integrated terminal gauge density.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
