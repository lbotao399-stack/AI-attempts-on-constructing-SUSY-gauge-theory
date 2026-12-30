# Measured paths on the positive sea

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [Lean entry](SeaGeometry/Measured.lean) · [Verification](REPLAY.md) · [Root rotations](../overlap_d01_root_orthogonality_20261230/README.md)

Shaoyang Guo (`guoshaoyang-pku`) operated GPT-6.3 Astra for this adjoint overlap construction supplement on 30 December 2026. Import `SeaGeometry.Measured` and open `XuGap.SeaGeometry`.

This proves the path geometry and finite summation in [Paths §1](../mass_gap_d01_vanishing_sea_mass_20261229/paths.md) on the original positive sea. The final estimate takes two **signed, already integrated** bounds as hypotheses. It keeps the original field order, periodic links, antiperiodic spin seams and sea denominator. It applies to one finite list, for example one path type at one width.

## Statement

Fix a residual stage with spacing $0<a\le1$, positive residual parameter and $na\le d$. Set $D=\lceil a^{-1/20}\rceil$. Choose an integer $r\ge4$ and write $R=rD$. The choice $r=100$ recovers the radius used in Paths. Define

$$
 E=B P\big((4r+1)^4+d^4\big)a^{4/5}.
$$

The [roster](SeaGeometry/Roster.lean) describes a row $f$ as a sum of packets. Each packet uses a single root site and open color. Its rays may end at different sites and use different spins. The following conditions have separate roles.

* The root labels are distinct. The sum of the squared absolute root weights, including the factor $\sqrt a$ in the weights, is at most $Wa$. In each packet the sum of the squared absolute endpoint weights is at most one.
* Within a packet, each endpoint occurs at most $B$ times. Each path is coordinate-monotone on a lift of coordinate spans at most half the period. Different paths may choose different signs.
* For the pointwise estimate only, at most $L$ entries over the entire list have the same endpoint **and** spin. This is counted before any cancellation.
* The [two-site hypotheses](SeaGeometry/SignedBounds.lean) hold at open color zero with $P\ge0$. They concern the Hermitian part of the ordered integral specified below.

[paths](SeaGeometry/Measured.lean) proves both bounds

$$
  \|f(U)\|_2\le\sqrt{LWa}\quad\text{for every }U,
  \qquad P_m(f)\le W E,
$$

where $P_m$ here is the integrated price `SeaRows.budget`. For the same list and any continuous second row $g$, [variation_sq](SeaGeometry/Measured.lean) proves

$$
 m V(f,g)^2\le W E\,[\|g\|_2^2]_m .
$$

Here $V$ is the [original absolute sum over whole heights](../overlap_d01_projected_sea_rows_20261230/SeaRows/Reading.lean). If the second row has norm at most $H$ on the active configurations, `variation_bound` gives $V(f,g)\le H\sqrt{W E/m}$. Neither variation bound uses the cross-root overlap $L$.

## An isolated traversal

Use circular distance on each coordinate, its sum `taxi` for path length and its maximum for the [tube](SeaGeometry/Distance.lean). [Characterize](SeaGeometry/Characterize.lean) and [Monotone](SeaGeometry/Monotone.lean) identify shortest routes with the lift condition. [Once](SeaGeometry/Once.lean) rules out a repeated physical link, even with the reverse orientation. [Slice](SeaGeometry/Slice.lean) splits the actual walk, preserving the ordered matrix product for every configuration, the seam signs and all link counts.

Suppose the endpoints $y,z$ are outside each other's $4D$ tube. Use the longer route $p$ from $x$ to $y$, with the other route $q$ from $x$ to $z$. In [isolate](SeaGeometry/Stretch.lean) only $p$ has to be shortest. Its length exceeds $2D$. Factor it as $abc$, with $b$ and $c$ each of length $D$. Every site $w$ touching a link of $b$ satisfies

$$
 D\le d_1(w,y)\le 2D,\qquad d_1(w,z)>2D.
$$

Indeed each subpath of $p$ is shortest. If $w$ lay on $q$, then $d_1(x,w)+d_1(w,z)\le |q|\le d_1(x,y)$, whence $d_1(y,z)\le2d_1(w,y)$. This [contradicts separation](SeaGeometry/Clearance.lean). Each selected link occurs once in $b$ and nowhere in $a,c,q$. Changing those links leaves the other three transports unchanged. Also $w$ is outside both coordinate tubes of any integer radius $h$ with $4h<D$. This last assertion measures distance to the two word sites. It imposes no separation between adjacent links of the traversal.

## From two ordered readings to the price

For the individual rays $f_i$ with common root and color zero, write $A_{ij}=$ `SeaRoots.physical` evaluated on $f_i,f_j$ in this order. The [Hermitian identity](SeaGeometry/Hermitian.lean) uses

$$
 K_{ij}=-\tfrac12(A_{ij}+\overline{A_{ji}}).
$$

The minus sign and the partner row in the second slot are part of the reading. By [sesquilinearity](SeaGeometry/Bilinear.lean) the integrated packet price is the real part of $\sum_{i,j}c_i\overline{c_j}K_{ij}$. Require $|K_{ij}|\le P$ inside the $R$ tube and $|K_{ij}|\le P a^8$ outside it when the **first** path has the displayed isolated traversal. The lemma `of_orders` also accepts separate estimates on the two orders. Swapping the rays preserves the norm of $K$, so either choice of the longer path suffices.

[Periodic box counting](SeaGeometry/Boxes.lean) allows wrap and saturation at the entire period. The [row bound](SeaGeometry/Neighbors.lean) is

$$
 B(2R+1)^4\max(P-Pa^8,0)+Bn^4Pa^8 .
$$

It also bounds the columns. Applying [the inequality](SeaGeometry/Schur.lean) $2|c_i c_j|\le |c_i|^2+|c_j|^2$ costs at most this amount per packet. Independent root rotations and equality of the color diagonals give [the exact sum](SeaGeometry/Price.lean) over root labels with their squared weights. The [scale bounds](SeaGeometry/Scales.lean) use $D\le2a^{-1/20}$ and $na\le d$. This proves the claimed price. The [pointwise argument](SeaGeometry/Overlap.lean) counts contributions in each spin and site slot and uses isometry of adjoint transports with either seam sign.

## Remaining construction inputs

To instantiate [Links §3](../mass_gap_d01_vanishing_sea_mass_20261229/links.md) one still needs the signed estimates on the given physical rows, including their allowed dependence on the links of the traversal. Geometry alone gives no gain in the integral. The measured lists, their counting estimates, the sum over widths and path types, local terms, contacts and higher matchings require separate inputs. This result assumes a positive sea mass. It makes no claim for the strictly massless measure or for any score.
