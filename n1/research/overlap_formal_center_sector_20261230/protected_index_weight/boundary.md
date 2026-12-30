# How large a boundary does removal of the protected index require?

Use [diffuse](diffuse.md) (F1)–(F3). Write
$\varepsilon=\sqrt{\ell/\beta}$, $\ell=1+\log\beta$.
For the union $R=\mathcal R(S)$ of four-cubes incident to
$m=|S|$ links let $H$ count the exposed three-faces of $R$
with cubical multiplicity. Let $U\in\mathcal T_\chi$ and
$Y$ be any admitted field of minimal index agreeing with
$U$ off $S$. Write $\eta=E_R(Y)$ and $q=|\nu(U)-\nu(Y)|/4$.
There is an absolute constant for the chosen tube such that
$$
 q\ \le\
 \frac{\eta}{48\pi^2/25}
 +C\left( \frac{m}{V}
       +\varepsilon\sqrt{H\eta}
       +H\varepsilon^3+\frac{H\varepsilon}{N^2}\right).             \tag{F6}
$$
In particular if $m=o(V)$ and $\eta=o(1)$ then
$$
              H\ \ge\ \frac{c}{\varepsilon^2(\eta+\varepsilon)}
                    \qquad (N\text{ sufficiently large}).
$$
Indeed either the square root term or the sum of the last
two terms must be bounded below. Use $N^{-2}\le\varepsilon^2$.
Here $H\le64m$ by incidence and $H\le32|\partial_p S|$.
For the latter bound every cube supporting an exposed face
contains a link in $S$ and one outside. The cofacial edge
graph inside one four-cube is connected, so that cube has
a mixed square. Charge at most eight three-faces per cube
and at most four cubes per square.

This strengthens the exclusion in (F2) in two useful ways.

* No $o(1)$-energy minimal filling is possible at $m=o(V)$
  with $H=O(\beta/\ell)$, for **any** fixed implied constant.
  Thus even all the connected masks of [repair](repair.md)
  at once miss the whole tube. This includes masks chosen
  adaptively with no restriction on the determinant price.
* With $\eta=O(\varepsilon)$, for instance with $\eta\le1/N$,
  one may exclude all masks satisfying $m=o(V)$ and
  $H=o((\beta/\ell)^{3/2})$. This covers arbitrary
  $m=o((\beta/\ell)^{3/2})$ and full interior boxes of
  $m=o((\beta/\ell)^2)$. The sizes in this second assertion
  are sharp in order for a geometric exclusion throughout
  the whole tube, as shown below.

Thus the lower bounds of (F1), (F4) and (F5) apply after removing
all eligible masks in these ranges. They do not bound from below
the rate of the ratio on a polynomial scale.

## Transgression on the boundary

Work in the frames of (F2) so that every fine link of $U$ is
within $C\varepsilon$ of the anchor $Q$. Use the same frame
change on $Y$. Take the common 16-sheet lift and the common
spatial smoothing of [geometry](geometry.md) (G1) for all
three fields. Use $q_R(X)$ for the sum of its oriented charges
in $R$, equivalently the lifted sum divided by 16. Locality gives
$$
 q=|q_R(U)-q_R(Y)|,\qquad
 |q_R(Y)|\le\eta/(48\pi^2/25),\qquad |q_R(Q)|\le Cm/V .
$$
Thus the issue is the potentially large starting energy of
$U$ in $R$. It suffices to control its **charge** there.

Use the cubical extension of A/cubical_index_action with one
more direction. On the lifted product with a single interval
place $Q,U$ at the two ends and identity links vertically.
Extend the vertical direction first, then the original four
spatial directions in their fixed order. This gives a smooth
connection with the prescribed tangential constructions at
the endpoints, up to frame. All interpolation charts exist
for large $N$. Indeed the first extension uses geodesics of
speed $O(\varepsilon)$, and all remaining incoming pairs are
$O(\varepsilon)$ under the bounded number of extensions.
For spatial pairs this is the same calculation as (G3).
For the vertical pair bounds see below. The spatial steps
are fiberwise for the spatial data. Restriction to a face
normal to an extended direction preserves its tangential
data up to the pulled-back frame, even for a frame depending
on the interval variable.

Let $D$ be an exposed three-face. No edge of $D$ belongs to
$S$, since the neighboring cube would then also be in $R$.
Hence $U$ and $Y$ agree on $D$. Write $a_D$ for the largest
corrected chord of $Y$ on its six squares. Along the initial
vertical geodesics any such square has chord at most
$$
                 C(a_D+N^{-2}+\varepsilon^2).
$$
In fact its four-factor product as a function of geodesic
fraction has second derivative of norm $\le C\varepsilon^2$.
Compare to the affine interpolation between its endpoints,
using $Q$'s face bound and the common lift signs. The remaining
spatial extension restricted to $D$ preserves this bound up to
a constant by the transverse and longitudinal estimates of
(G3) just on the face. Thus all purely spatial curvatures
tangential to $D$ satisfy the same bound.

Curvatures involving the interval are $O(\varepsilon)$.
Initially this is the velocity bound. At a spatial extension
the longitudinal component with the interval is bounded by
the old mixed magnitude times the bounded smoothing derivative.
For a continuous transverse pair involving the interval use
the affine curvature formula with commutator of connection
differences, one involving the interval. For a remaining
mixed pair use the endpoint formula for $C(s)$ in the mixed
case of (G3). The two endpoint expressions and both $B_l,B_r$
in that formula are vertical mixed quantities, each
$O(\varepsilon)$, and the four multiplying operators are
bounded. This proves the induction, with no assumption that
the site rotations used in the various charts are constant
along the interval.

Stokes' theorem for the closed four-form
$(8\pi^2)^{-1}\operatorname{Tr}(F\wedge F)$ on the lifted
cubical chain $[0,1]\times R$ now gives
$$
 |q_R(U)-q_R(Q)|
      \le C\varepsilon\sum_{D\subset\partial R}
                        (a_D+N^{-2}+\varepsilon^2).
$$
Apply the theorem cellwise and cancel internal faces.
Each summand on the side uses one vertical and one spatial
curvature. The covering degree cancels in the bound.
Every square belongs to at most four three-faces and contributes
at least one eighth of its squared chord to $\eta$ if incident
to $R$. Thus $\sum_D a_D^2\le32\eta$. Cauchy–Schwarz proves
(F6). No boundary regularity or bound on the diameter of
$S$ entered.

## The order at small energy cannot be enlarged indiscriminately

For **each** class and pair of signs take $Q$ as in (F3).
For $L=\lceil K/\varepsilon\rceil$ with a sufficiently large
fixed $K$, there are fields $U$ in the tube and minimal
comparators $Y$ with
$$
 \begin{gathered}
   \nu_U=2\chi r,\quad s_U=r,\qquad \nu_Y=2\tau h,\quad s_Y=h,\\
   U=Y\text{ off }S,\qquad E_{\mathcal R(S)}(Y)<1/N,\\
   |S|=8(2L+1)^3,\qquad H\asymp L^3.                                \tag{F7}
 \end{gathered}
$$
The same example admits an enclosing full interior Dirichlet
box of $\asymp L^4$ links with $H\asymp L^3$ and the same
energy bound there. The construction gives positive-measure
sets at each sufficiently fine cutoff. No assertion of an
affordable determinant price at these sizes is made.

Reverse the bundle change of [islands](islands.md). In a
smooth patch of $Q$ away from wraps insert the signed clutch
giving the minimal target bundle. Use the common determinant
line as in (I1), twisting the protected lift there if needed. Its absolute degree is
$q=1$ or $2$. Use a single smooth map $g:S^3\to SU(2)$ of
that degree, with sign chosen by the bundle comparison there.
Here is an explicit choice of the connection in the two charts,
in local coordinates scaled to the insertion radius. Extend
$g$ radially on the punctured patch. The inner traceless
potential is zero on the ball of radius $5/2$. On the outer
chart starting at radius $1/2$, use the corresponding pure
gauge on radii through $5/2$, taper it smoothly to zero
before radius $3$, then turn on the original background
by a cutoff from radius $3$ to radius $4$. Take an overlap
strictly within the pure region. The determinant connection
is common. This realizes the chosen clutch and is flat in the
represented connection throughout the ball of radius $5/2$.

Dilate this template down to coordinate length $L/N$ per unit,
centered at an interior lattice vertex. Exactly as in (I1)
one may expand the template to fixed physical size and then
interpolate to the fixed smooth minimal target. The represented
face chords stay $O(L^{-2})$ along the varying-scale part,
and $O(N^{-2})$ on the fixed part, so the shrinking end $Y_0$
has the desired minimal index. Use the same local determinant
frames and continuous lift roots as in (I1). In particular
one may take all local roots in the smooth chart, since
the double-wrap signs are absent there. Outside the inserted
patch keep $Q$ unchanged.

Use the inner frame at vertices of $[-L,L]^4$ about the
center and the outer frame elsewhere. The crossing links
$S$ are exactly those with one endpoint inside. The rescaled
interface has radii between $1$ and $2+O(1/L)$, inside the
overlap which can be taken to contain $[3/4,9/4]$.
The only links in the modified patch which may differ from
identity by more than $C/L$ are the crossing links, since
all other unit edges can use one smooth chart with bounded
rescaled connection. Tangential corner edges are included
in this reasoning. Every four-cube incident to $S$ lies
within the flat region for large $L$. The same holds for the
enlargement to interior links in $[-L-2,L+2]^4$. Hence both
regional energies of $Y_0$ vanish. Counting the two ends of
the four directions gives the stated size of $S$. For its
incident cubes the exposed faces on any side away from
corners already number $\gtrsim L^3$, and the upper bound
follows by incidence.

Obtain $U_0$ by replacing only those crossing links by the
local identities. Then $\|U_0-Q\|_\infty\le C/L+C/N$ in
these frames. Taking $K$ large places it strictly inside
the tube, with index $2\chi r$. In a sufficiently small
open product of one exterior and two sets of crossing links
the strict inequalities persist. Both leading coefficients
are simultaneously positive on a nonempty open subregion.
Indeed each projection to a full field is open. In either
image the relevant analytic coefficient is nonzero on a
dense open set by the path to its smooth target, just as
in (I1). Pull back both dense open sets and intersect.
This proves (F7), including positive density for either
projection. It does not estimate the probability of the
intersection in any cutoff-independent units. In particular
the example tests a proposed enlargement of the **geometric**
exclusion and supplies no counterexample to the integral bound.
