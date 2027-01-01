# Real frames, their analytic neighborhood and the sampled bonds

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. This verifies the predictor facts needed
for the real integration on the selected SU(2) lattice. Use the
actual choices of
[the reference, pp. 36–38](https://github.com/yang-mills-group/OpenAI-informal-20261115/blob/6ca21d98b4022263fd7f2a3de5b5913b8495ee02/continuum-yang-mills-theory.pdf)
and [Stationary §1](../overlap_adjoint_20261205/overlap_occupied_stationary_dec24.md).
The proof uses the unit quaternion representation, including on
the large field branch. A neighborhood estimate below is uniform
in the number of sites in a frame. Derivatives with respect to
individual links in predictors are used here only at fixed $L$.

## 1. A bound on every minimizing frame

Identify the group with the unit sphere in the real quaternions.
The normalized Hilbert–Schmidt metric is Euclidean distance, so
$r(U)=|1-U|$, $s(U)=1-\Re U$, $k(U)=\Im U$, and
\[
                  |k(U)|^2=r(U)^2-r(U)^4/4.                          \tag{1}
\]
Both multiplications by unit quaternions are isometries. Take a
patch of $m$ sites, with pair transports $W_{ij}$ averaged over
coordinate order. Reverse pairs have the inverse distribution
and self transports are one. A minimizing frame $h_i$ maximizes
the mean of $\langle h_i W_{ij},h_j\rangle$ over all pairs.
Fixing one root gives the same minimum by simultaneous left
rotation. Put $D_i=\operatorname{av}_{j,W}|1-W_{ij}|$ and
$D=\operatorname{av}_i D_i$. We claim that for one common
$c\in SU(2)$ every minimizing frame satisfies
\[
                       |h_i-c|\le C D_i                               \tag{2}
\]
when $D$ is sufficiently small. In all cases the mean displacement
for a suitable $c$ is at most $CD$.

Indeed by testing a constant frame and using
$|1-W|^2\le2|1-W|$, the mean square pair error is at most $2D$.
The mean of $|h_i-h_j|^2$ is therefore at most $8D$. For the
mean $a=\operatorname{av}_i h_i$ this implies $1-|a|^2\le4D$.
Each $h_i$ maximizes the dot product with
$a_i=\operatorname{av}_{j,W}h_j W_{ij}^{-1}$. To include the
self term, first omit it in the coordinate maximization and then
add the old vector $h_i/m$, which preserves the maximum.
The argument also applies at the root by global minimality.
Thus $h_i=a_i/|a_i|$, since after adding that term
$|a_i|\ge 1/m$. With $c=a/|a|$ use
$|a_i-a|\le D_i$ and
$|h_i-c|\le 2|a_i-a|/|a|$. For larger $D$ use the diameter
bound on the mean. This proves both assertions.

On the good branch apply the prescribed path gauge so that
every $W_{ij}$ lies within $\delta_F$ of one. Rotate all $h_i$
on the left to arrange $\operatorname{av}_i\log h_i=0$.
For clarity, after (2) first use $c^{-1}$ and then solve
$\operatorname{av}\log(\exp u\,c^{-1} h_i)=0$ near zero.
Its derivative in $u$ is within $C(|u|+\delta_F)$ of the
identity. Subtracting the equation from $u$ gives a contraction
on a ball of radius $C'\delta_F$ for small $\delta_F$.
This step has constants independent of $m$.

Write $h_i=\exp u_i$ in this slice, and use the gradient of
the pair cost with respect to the **average** Euclidean pairing
on the $u_i$, projected onto mean zero. At $u=0,W=1$ its
derivative there is $2I$, because the quadratic cost is
$\tfrac12\operatorname{av}_{i,j}|u_i-u_j|^2$.
On the complex sup ball of radius $\epsilon$ in $u$ and the
pair logarithms the derivative differs from $2I$ in sup
operator norm by $C\epsilon$, and the value at $u=0$ is
bounded by $C\sup|\log W|$. To see the uniformity, a gradient
coordinate is a sum of two normalized partner averages of
first derivatives of one analytic pair cost, followed by
mean subtraction of norm at most two. A direction differentiates
one or both endpoints with bounded total cost on this ball
by the analytic exponential series in fixed dimension. A
second direction gives the stated Lipschitz estimate. Here
the real scalar products continue bilinearly.

Subtract half the gradient from $u$. The resulting map is
contractive in a fixed small ball and maps it into itself
for small enough pair logarithms. Iteration from zero
converges uniformly on a smaller complex polydisc and gives
the analytic solution. Every real minimum in the tested branch
is in this ball by (2) and recentering, for the small threshold
fixed before $L$. Thus the physical rooted frame, obtained by
multiplying by the inverse solution at the root, is unique
there. The weighted bond mean has the even simpler formula
$a/|a|$ for $a=\sum_x w_x X_x$ when the minimum $1-|a|$ is
below $\delta_Q<1$. This formula is analytic around the
identity by the corresponding bilinear square root. All
claims concern the stipulated open branch. At larger fields
the selected outcomes below are used without differentiating
a sampling decision.

## 2. The shared frame estimate across a coarse square

Take a containing rectangular lift of side $n\asymp_J L$
around the four patches and all connector lines. There
is an axial gauge $g$ on this box with
\[
             \sum_e |1-U^g_e|\le C n\sum_p r(U_p).                    \tag{3}
\]
For a fixed coordinate order, average the displacement
of each bond over the choice of axial root. Slide the
appended bond backwards through later coordinate segments.
At each exchange the change has exactly the chord of one
plaquette. For a given plaquette in the two exchanging
directions, two transverse coordinates each have one
free choice of size $O(n)$ among root and endpoint, and
the bond direction has one such choice since the endpoint
is fixed to bounded ambiguity. The traversed direction
has at most $n^2$ choices. The multiplicity $O(n^5)$
divided by the number of roots proves (3). The same argument
on an individual patch supplies eligible fallback frames.
For a **fixed** root the maximum displacement on the box
is bounded by $Cn\max_p r(U_p)$, by the length of the
slide. Thus on fixed predictor boxes sufficiently small
plaquettes imply the tested analytic branch, by bounding
every path test in this gauge and using §1. All derivatives
of a prescribed order are bounded at fixed $L$ on a smaller
such neighborhood.

In the gauge $g$ set $H_{y,x}=h_{y,x}g_x^{-1}$ for each actual
frame. For suitable $c_y$ we have
\[
      \sum_{x\in D_y}|H_{y,x}-c_y|
                            \le C_J L^2 \sum_{p\ \rm in\ box} r(U_p).
                                                                         \tag{4}
\]
On the minimizing branch use the mean form of (2) on the
transformed transports. A fixed edge is traversed in at
most $C n^5$ ordered pair paths, since the two endpoint
coordinates along the edge are free and exactly one
coordinate in each transverse pair is free. Divide by
$m\asymp_J L^4$ and use (3). On the fallback branch
$|H_{y,x}-H_{y,x'}|$ across neighbors is bounded by the
sum of the link displacements in the two gauges. Their
totals obey (3) and the eligibility inequality. Sum along
pair paths with the same multiplicity and select the
endpoint giving at most the average deviation. This proves
(4) for every allowed sample.

The weights are bounded by $L^{-4}$ since convolution by
a probability contracts the supremum. Both translated
endpoints have these same weights. Thus the two frame
errors in the weighted connector chord after rotations
$c_y,c_z$ cost $C_J L^{-2}\sum_p r(U_p)$. A given link
belongs to at most $L$ straight connectors for one bond,
so (3) gives the same estimate for the paths themselves.
A nearest mean differs from one in these rotations by
at most twice this average chord. On the sample branch
the average chord is at least $\delta_Q$, since the cost
at one is bounded by that chord and the minimum is at
least $\delta_Q$. The diameter bound then applies to
each sampled outcome with factor $2/\delta_Q$.

Set $n_b=r(V_b Q_b^{-1})$. The same rotation is used
on both appearances of any corner, and a reversed bond
uses the inverse of the same outcome. Telescoping gives
\[
       r(V_q)\le \sum_{b\in\partial q}n_b+
                    C_J L^{-2}\sum_{p\in{\cal B}(q)} r(U_p).          \tag{5}
\]
Each fine square belongs to at most $C_J$ boxes. This
multiplicity is independent of $L$. In the fine tree slice
one also has
\[
          r(U_e\bar V_e^{-1})
             \le C_L \sum_{p\in{\cal B}(e)} r(U_p)+ n_{b(e)}          \tag{6}
\]
with the last term absent inside a cell. Indeed a path
through the two trees and $e$ has product $U_e$ and
length at most $8L+1$. In the containing box compare
it in gauge $g$ to the predictor. Equation (4) at a root
bounds the distance between $c_y$ and $g_{Ly}^{-1}$ since
the rooted frame equals one there. Use (3), with possible
edge repetitions bounded by the path length, and the
predictor estimate above. On an internal edge close with
the same tree and compare to the identity. These arguments
allow different trees in every block and retain all tested
patches in the support.
