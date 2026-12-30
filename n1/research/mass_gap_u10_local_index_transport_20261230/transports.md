# The original block kernel in the transport distance

We estimate [(3) of the theorem](statement.md) directly.
There is no rank test, inverse kinetic kernel or gauge fixing
of the whole torus in this argument.

## 1. Two counting estimates

Use one local unit and consider two independent endpoints
integrated in a unit cube. Each positive edge of a mesh
$h$ is used, in either orientation, on a set of measure at
most $C h^3$. Its three transverse coordinates are fixed
rounded endpoint coordinates. Telescoping the unitary
products gives

$$
 \int_{Q^2}\|T_U-T_V\|
 \le C h^3\sum_{e\in Q^+}\|U_e-V_e\| .                 \tag{11}
$$

Here $Q^+$ enlarges the cube to include the incident
edges. This proves the preliminary-change assertion.

Now let $H=Lh$ and let $D_b$ be the fine straight product
between consecutive coarse roots. Use the same torus and
aligned periodic lifts. Identify the lower vertex of each
fine cell with its lower coarse root by a fine coordinate
path. This is **one measurable frame change for all pairs**.
Compare the two polygons between the endpoints by commuting
the short offsets through the long segments. There are a
bounded number of rectangles, with each short side or
endpoint offset of length at most $C H$. Each fine face
is used with bounded multiplicity. To encounter a given
face, the long segment must be within $C H$ of it in
three transverse coordinates, or an endpoint must be
within $C H$ in four coordinates. This costs measure at
most $C H^3$. An equivalent construction moves each
axis segment to its root line one transverse coordinate
at a time, then contracts the bounded end polygons by
sorting axes. Hence

$$
 \int_{Q^2}\|T_U-T_D\|\le C H^3\sum_{p\in Q^+} r_p .
 \tag{12}
$$

The identities use the continuous endpoint order in
both polygons even when a snapped leg has length zero.
Nothing is inferred about a fixed worst-case path.
For $\sum r_p=O(h^{-2})$ the last cost is $O(L^3h)$.

## 2. All frame and bond choices

Use the rooted predictor of November §7.1, pp. 36–38,
at [the archived manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02)
and [the overlap convention](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/77716e5691abaab7f3819a5102a703f2797b8aa9/n1/research/overlap_adjoint_20261205/overlap_occupied_stationary_dec24.md).
See also [the choice predicates](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/77716e5691abaab7f3819a5102a703f2797b8aa9/n1/research/overlap_adjoint_20261205/overlap_np_first_predictor_actual_choices_dec26.md).
Use $n$ for a common upper bound for the native side
of a box containing both frame patches, the comparison
paths and the straight product for one bond. It can be
taken of order $(J+1)L$. Take actual short lifts with
$n h=o(1)$ in these local units.

Let $R_b$ be the sum of all fundamental plaquette
chords in this box. Any two of the coordinate paths
in one comparison, including the axial paths through
another site, differ by loops of length $O(n)$.
Bubble sorting their axes and cancelling equal and
opposite steps takes $O(n^2)$ swaps in an enlarged
fixed multiple of the box. Enlarge $R_b$ accordingly.
Each swap costs at most $R_b$ in operator norm.
This crude bound suffices.

* In the frame minimization use as competitor the
  axial paths from the given root. All the ordered
  comparisons then have chord at most $Cn^2R_b$,
  hence the average Wilson cost is at most
  $Cn^4R_b^2$. The individual term comparing a site
  to the fixed root in one order has weight at least
  $1/(24 p_0^2)$, where $p_0\le C n^4$ is the patch
  cardinality. Thus every selected minimizing frame
  differs from the corresponding axial transport by
  at most $C n^6 R_b$.
* The sampled frame is a product of axial paths
  with the root frame removed. The same comparison
  holds by the loop estimate alone, for every
  eligible tag.
* Each fine transport sample $X_x$ for the coarse
  bond therefore obeys $\|X_x-D_b\|\le C n^6 R_b$.
  In the minimizing branch of the bond rule, take
  $D_b$ as competitor. The mean squared chord from
  the minimizer to the samples is no larger than
  that from $D_b$. The triangle inequality in the
  probability-weighted $\ell^2$ norm gives
  $\|Q_b-D_b\|\le 2\max_x\|X_x-D_b\|$.
  The sampled branch satisfies the bound directly.

At most $C n^4$ such enlarged stencils contain a
given fine plaquette. Thus for the **actual** output
$V_b$ with noise chord $\xi_b=\|1-V_bQ_b^{-1}\|$,

$$
 \sum_{b\in Q^+}\|V_b-D_b\|
 \le \sum_{b\in Q^+}\xi_b+
               C n^{10}\sum_{p\in Q^{++}}r_p .          \tag{13}
$$

All possible outcomes and the actual shared tags
are covered. The exponent ten is deliberately loose.
No assumption that the minimizing branch is used
on the whole patch has entered. Periodic seams cause
no change. All paths were compared on their common
lift using fundamental periodic gauge links.

## 3. Costs in a history

Suppose the actual raw fields satisfy
$\sum r_p\le C_h h^{-2}$ in the needed patches,
with $C_h$ allowed to grow. Suppose also
$\sum \xi_b^2\le B$ in the coarse patch.
Then by (11)–(13) and Cauchy–Schwarz the comparison
between the raw systems costs at most

$$
 C\big(n^{10} C_h L^3 h + \sqrt B\, H\big).
 \tag{14}
$$

For fixed $L,J,C_h,B$ this tends to zero. For a
changing schedule we require the displayed expression
to tend to zero and the determining hull to fit.
The variables have been compared in a common unit.
[The application](application.md) changes local units
in factors at most two when necessary.

On the positive probe law the noise condition has
a direct proof. Given the actual predictor outcomes
and finer data, the chronological draws on distinct
positive bonds have product Haar density proportional
to $\exp(-\beta\kappa \xi_b^2/2)$, with the original
fixed $\kappa>0$. For $0<\theta<1$ and $m$ distinct
bonds,

$$
 \mathbb E\exp\left(\frac{\theta\beta\kappa}2
                        \sum_b\xi_b^2\right)
 =\left(\frac{Z_{(1-\theta)\beta\kappa}}
               {Z_{\beta\kappa}}\right)^m
 \le C_\theta^m .
$$

Here $Z_\lambda=\int e^{-\lambda(1-\operatorname{Tr}U/2)}dU$
is comparable to $\lambda^{-3/2}$ for $\lambda\ge1$
by the polar density $\sin^2\alpha\,d\alpha$ and
$1-\cos\alpha\asymp\alpha^2$ on $[0,\pi]$. The
estimate is independent of the shared tags and is
unchanged after averaging over the finer data. For
$m=o(\beta)$, choose $B$ large enough to pay the
center count by Markov's inequality. No near-one
coefficient for the noise, or change in the original
stiffness, is needed.
