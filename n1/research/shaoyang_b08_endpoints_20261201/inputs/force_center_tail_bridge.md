# The original force/current bracket and its signed center-area remainder

Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra Pro,
`/root/forest_mass_route`. Task `cliff40-15`, original Wilson–Majorana
B08.3. This calculation combines the explicitly pinned PR 221 force identity
with the separately pinned PR 207 signed cofactor estimate. It makes no
change to the original measure, source, cutoff prescription or scored criteria.

## Inputs and common domain

The force identity is equation (10) of PR 221,
`673c63e3422c158c5b1def06541a77e08d8e5579`,
`b08_joint_haar_block_20261129/comparison/physical_orbit_covariance_and_residual.md`.
Its denominator is the actual original

\[
N^3Z_Nc_2(N/3)
=\sum_a\left\|T^{(N/3-2)/2}
(T_{\chi_a^E}+T_{\chi_a^B})T^{(2N/3-2)/2}\right\|_2^2.
\]

Use PR 207 at `9b2b66c2bf155a6590552a8bd86e509806048b42`,
`b08_center_ward_20261128/sparse_center_current.md`, equation (3), and
`reviews/forest_current_columns.md`, equation (1). Their common family is

\[
3\mid N,\quad N\ge36,\quad t=N/3,\quad \beta=4\log N,
\quad \max(-1/2592,-3/(25\log N))\le m\le1/2592.
\]

Both sources use the original periodic links, antiperiodic temporal
Majorana field, normalized product Haar measure and the same oriented
vacuum. The inherited estimate is uniform as the cutoff tends to infinity;
it does not supply a numerical onset cutoff.

In the notation of the pinned total-area proof, `D` is the set of
plaquettes where the actual fundamental lift differs from a
Wilson-maximizing periodic lift over the same adjoint field. All flat
center lifts are included. A maximizing signature exists because the
fiber is finite, and ties of different signatures have Haar measure zero.
`P_{m,I}` is the complementary Pfaffian with the fixed list `I` of
deleted original Majorana coordinates. For every fixed list length `2l`
and every fixed positive `L`, the inherited theorem is

\[
\limsup_{N\to\infty}\frac1{N\log N}\log
\sup_{m,I}\frac1{Z_N}
\int W|P_{m,I}|\,\mathbf1_{\{|D|>LN\}}\,dH
\le-\frac72L.
\tag{1}
\]

The original complete-current lower bound on this same mass interval is

\[
\limsup_{N\to\infty}\sup_m
\frac{-\log c_2(N/3)}{N\log N}\le6.
\tag{2}
\]

## Exact decomposition after the original Haar integration by parts

First establish the entire original identity of PR 221 on the full
compact integral. Then split each of its integrands by

\[
1=\mathbf1_{\{|D|\le2N\}}+\mathbf1_{\{|D|>2N\}}.
\tag{3}
\]

No indicator is differentiated. In particular no restricted-domain Haar
integration by parts is asserted, and the source contacts generated in
the original full-domain identity are already present on both parts of
(3). The sum of the two parts is exactly the original signed bracket.

The companion complete coefficient inventory by
`/root/force_current_estimate` gives, after the original full spinor
readout, the following absolute sums of coefficients of the ordered
Grassmann polynomial inside that single bracket:

\[
\begin{array}{c|c}
\text{original Grassmann degree}&\text{absolute coefficient sum}\hline
2&N^6(18662400\beta+746496)\\
4&895795200N^6.
\end{array}
\tag{4}
\]

The degree-two row contains the full gauge force, the magnetic/completed
current term and the scalar complete-current term with their original
coefficients. The degree-four row contains the complete Wilson fermion
force, both hopping orientations, the differentiated source and the
opposite current. Both source placements and all original spinor outputs
are included. Coincident Grassmann indices either give zero or contribute
to the same finite complementary-Pfaffian expression. No inverse of a
fixed-field Wilson matrix is used.

It follows directly from (4), before any asymptotic estimate, that the
absolute value of the part of the original bracket supported on
`|D|>2N`, divided by `N^3 Z_N c_2(N/3)`, is at most

\[
\begin{aligned}
\frac{N^3}{c_2(N/3)}\Bigg[&
(18662400\beta+746496)
\sup_{|I|=2}\frac1{Z_N}
\int W|P_{m,I}|\mathbf1_{\{|D|>2N\}}\,dH\\
&+895795200
\sup_{|I|=4}\frac1{Z_N}
\int W|P_{m,I}|\mathbf1_{\{|D|>2N\}}\,dH\Bigg].
\end{aligned}
\tag{5}
\]

Every coefficient in (5) has at most polynomial growth in `N` and
`beta`. Equations (1) and (2) therefore give the upper logarithmic
rate

\[
6-2\left(\frac72\right)=-1
\tag{6}
\]

for (5), uniformly on the stated forest mass interval. Multiplication by
the exact `-2/15` in the full source-matched Haar identity preserves this
rate. The same estimate applies to the difference between the original
whole linked pairing and the one obtained by replacing the complete
bracket by its `|D|\le2N` part while retaining the **original** denominator.
There is no change to a conditional or electric-only denominator.

## Finite tail bound and order of limits

For each fixed `0<gamma<1`, the proof of the pinned cofactor theorem
provides constants independent of `N,m,I` such that either supremum in
(5) is at most

\[
C_{\gamma,l}(1+\beta)^l
\sum_{k>2N}
\left[C_2C_\gamma N^{1/2}(1+\log N)^6e^{-\gamma\beta}\right]^k,
\qquad l=1,2.
\tag{7}
\]

Once the bracket in (7) is less than one this is bounded by its first
term divided by one minus that bracket. One first takes the cutoff
upper limit for each fixed `gamma`, then the infimum over `gamma<1`.
This yields (1) without requiring constants uniform as `gamma` tends
to one. It also prevents interpreting (6) as an explicit small-cutoff
numerical certificate.

## Scope and the remaining calculation

The surviving part of the bracket is an actual signed compact integral
over every adjoint field, with all original fermionic coordinates and
all flat center lifts still present. Equation (6) controls the error in
separating the large center-disagreement part from it, in the scale of
the complete physical current. It supplies no small upper bound on the
surviving part. In particular no physical endpoint sign, nonzero tuning
determinant at a root, or admissible tuned family follows from (6).

The shorter local free-patch comparison of PR 207 has upper error rate
`-379/150` on `N log N`. Dividing that estimate by the complete-current
floor (2) gives `6-379/150=521/150`, which does not imply decay. Even a
collar of radius `N/6` with the proved four-faces-per-slice geometry gives
only rate `-8/3`. Thus merely enlarging that collar cannot replace (5).
The connected center surface spanning the full separation has rate
`-16/3`; the same comparison with (2) leaves `2/3`. A stronger current
floor or a joint signed surviving-source estimate is still needed for
those local comparisons.

No existing scored leaf is completed by this method result.
