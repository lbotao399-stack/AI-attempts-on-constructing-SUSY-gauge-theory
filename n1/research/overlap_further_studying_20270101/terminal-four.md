# Controlling the marked remainder by the four missing slots

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. This note replaces the extra smallness
assumption on the **whole** higher-slot part of the fitted column
in [Variable pair §§4–5](../dot_variable_pair_actual_mid_and_physical_contour_sources_20261231/B7-actual-variable-schedule-P-Band-and-pure-calibrated-magnetic-pair-lower-dec31.md).
It uses the bounded column theorem on A and the terminal comparison
to that column. It applies on either the original magnetic patch
or [the periodic one](periodic-band.md), with the corresponding
input assumptions. It keeps the calibrated mark of the chosen
schedule. There is no claim of tunability on an already fixed
schedule with specified constants.

## 1. What must be uniform

Here $h=h_0$ is the **terminal** slot weight. The initial smoothing
index $J_0$, the unit-side continuum connection and profiles are
fixed before choosing the block ratios. Let $m_0=\lceil L(J_0)^{1/3}\rceil$.
We use the following consequences of the cited estimates.

1. For the normalized A column with the constant input $v_+$ at
   weight three, the sum at each root of absolute coefficients
   times $e^{2c}h^k$ is bounded by $K$ on the active regular
   chart. Here $c$ is the support cover and $k$ the number of
   coordinate slots. One spare positive cover exponent in place
   of two suffices, with the corresponding change in the tail.
   The bound $K$ is fixed **before** $L(J_0)$ and $h$, by
   [Columns (5) and its proof](../overlap_adjoint_20261205/overlap_schedule_columns_dec26.md)
   (blob 0af3494e8e99bbc22130965f8848da43fbe0af50).
   The same coefficient majorant can be used in local frames
   since changes by site unitaries preserve the slot vector norm.
   In a coordinate expansion a fixed factor per slot can instead
   be included in the ratio of weights below. On the smooth patch
   all good indicators are one and exceptional terms requiring
   a failed test vanish. For a common lift this assertion refers
   to the terminal arguments. Already integrated high-scale
   fluctuations remain in the regular coefficient.
2. The exact constant reading on the short regular terms is
   $P_3 U_0^o v_+=v_+$. By
   [Fields (3)](../overlap_adjoint_20261205/overlap_fields_all_dimensions_dec25.md)
   it uses **only two** slots and includes $h^2$. There are no
   zero-slot terms: the quarter turn has character $-1$ on
   this mark, as in [Equivariance §1](../overlap_adjoint_20261205/overlap_schedule_charge_equivariance_dec27.md).
   At the minimal weight there are no lower readings. One may
   project the column to that character. Its even parity then
   leaves $k=2,4,6,\ldots$.
3. Use [Band (7)–(10)](../mass_gap_20261227/gap_twisted_band_dec27.md)
   on the actual terminal graph, with bounds uniform in the fine
   depth. For a creation at site $z$ the four missing components
   are the rows of $E_n^*(1-H)$ on a coordinate vector. Denote
   the adjoint matrix of these rows by $V_n$. In site frames,
   for a fixed smooth orthonormal continuum kernel frame $v$,
   \[
       \|V_n-J_n v\|_2\le C_L/n,\qquad
       \|V_n\|_\infty\le C_L n^{-2},
       \qquad J_n v(z)=n^{-2}v(z/n).                                \tag{1}
   \]
   The first estimate includes $\|H E_n\|_2=O_L(n^{-2})$
   on the four columns since $F E_n=0$. Use the site matrix
   Hilbert–Schmidt norm, so site frame changes preserve (1).
   Here and below $C_L$ may depend on the fixed initial ratios,
   projection and graph bounds, **before** choosing $h$, by
   [Stationary, Theorem 1st assertion](../overlap_adjoint_20261205/overlap_schedule_stationary_dec26.md)
   and [Integration §1](../overlap_adjoint_20261205/overlap_schedule_step_dec26.md).
   In particular we do not assume a bound on the scaled maximum
   $n^2\|V_n\|_\infty$ independent of the ratios.

Factor $a_0^4$ from each singleton and $A(U)$ from the terminal
matrix element once. The claim is that for a pair of columns in
1–2 times the respective root profiles, the resulting value,
**multiplied by $h^4$**, is
\[
 \begin{split}
 &(\tau H_f)(\tau H_g)-\tau(H_fH_g)+\mathcal E,\\
 &|\mathcal E|\le C_0 e^{-m_0}+ C_L' h^{-2}+o_{x\to\infty}(1).       \tag{2}
 \end{split}
\]
Here $H_f=\int v^* f v$, $\tau=\operatorname{Tr}_{\mathbb C}/2$,
and $C_0$ is fixed before the ratios. The last limit is at
fixed ratios and weights with the usual delays. It includes the
flat replacement of short coefficients in the weak chart. The
comparison to the actual auxiliary singleton and unmarked and
joint errors is treated in §4.

## 2. More than four slots

For $k$ slots in the product, Band (10) bounds an individual
matrix element after division by $A(U)$ by
$C_L n^{-8} c_L^k$. Choose $c_L\ge1$ before the slot weight.
This is possible since those constants only measure the projected
coordinate slots, the graph and the missing frame. For $k>4$
one has $k\ge6$. Thus if $h\ge c_L$,
\[
              h^4(c_L/h)^k\le c_L^6 h^{-2}.
\]
Sum against the weighted coefficient bounds at the two roots
and use exactly $n^8$ choices. This gives the second error of (2).
The higher-slot norm itself may remain of order one. The suppression
uses the two **extra actual slots** relative to the four required
by the kernel. Estimating all words by the same bound after
discarding the full slot weight would lose this gain.

## 3. Exactly four slots and the order of constants

There must be two slots per mark, and all four must be creations
in the missing space. Replace $V_n$ by $J_n v$ in this four-column
determinant **including the long terms**, prior to discarding
any tails with fixed cover. We justify this replacement even if
the coefficients depend on the terminal links at every root.

First discard cover $c>(1+\log n)^2$ at either root by 1 and
Band (10). This costs $C_L e^{-(1+\log n)^2}$ in the stated units.
On the remaining support a coordinate slot has displacement from
its root bounded by a fixed polynomial in $1+\log n$ at fixed
ratios. Indeed the connected cover bound is
$C_L(1+c)b_0$ in terminal lattice units, and $b_0=O((1+\log n)^2)$
on the chosen side $n\asymp x^{1/4}S_x^{-3/8}$. Keep projection
tails in $V_n$ itself. Use local lifts for the coordinate
displacements, with their actual seam transformations.

Telescope the four factors in the determinant. The three unchanged
factors cost $C_L n^{-6}$. For the changed factor put
$e(z)=\|(V_n-J_n v)(z)\|$. For each allowed displacement $u$,
\[
            \sum_o e(o+u)\le n^2\|e\|_2\le C_L n .
\]
At fixed roots the sum of the weighted coefficients is bounded.
Thus one may use the maximum of $e(o+u)$ over displacements,
bounded by the sum over the polynomially many allowed $u$.
Summing the other root costs $n^4$. The total error is at most
$C_L(1+\log n)^{C_L}/n=o(1)$. The determinant bound only uses
site norms, so the estimate is unaffected by frame changes. No
uniform bound on coefficients at translated roots **by the same
coefficient list** is needed.

After the replacement the supremum of each slot is at most
$\|v\|_\infty n^{-2}$ with the continuum constant fixed before
$L(J_0)$. The weighted sum for cover $\ge m_0$ at either root
now costs $C_0 e^{-m_0}$, by 1 and the two root counts. This
order of operations avoids the unjustified requirement
$C_L e^{-m_0}\ll1$ with a constant depending on the ratio being
chosen.

For the remaining short two-slot terms replace links by the flat
ones **in the coefficients**, with the weak radial derivative
estimate of [Pair §4](../mass_gap_20261227/gap_twisted_pair_dec27.md).
Its relative cost at fixed ratios and $h$ is bounded by
$C_{L,h}(1+b_0)^C n^{-2}/t_0=o(1)$ using $n^{-2}/t_0\le S_x^{-1/4}$.
The short smooth sample can be moved to the root in the same
frame for another $o(1)$, by its bounded first derivatives and
the short path lengths. At the root use 2 from §1 with the
constant plus test. The two factors $h^2$ are exactly the
multiplier $h^4$ in (2). The Riemann sums and the paired
Pfaffian polarization of Pair (9) give the leading expression,
proving (2).

## 4. Restoring the complete integrand

Use the same schedule freedom as Integration §1. Fix the desired
tolerance below $\lambda_f\lambda_g$ from
[Undivided pair §2](undivided-pair.md).

* Choose the initial ratio sufficiently large for the first
  error of (2) and the pre-ratio requirements of Columns.
* Choose $h$ above the stationary and integration requirements
  and large enough for the second error. Raise the later weights
  with the prescribed neighboring ratios. The normalized mass
  mark is that of this schedule throughout, including all $h$
  factors. This choice is made before the reference coupling,
  not by altering $h$ in a measured word.
* At fixed initial data take $x$ and the delays large enough
  for the last error and the following comparisons.

Specifically, keep the inputs of Variable pair §§1–3 on the
chosen cover, including the single-mark comparison and its
actual calibration. The difference between the true auxiliary
singleton divided by $a_0^4$ and the A column at the same profile
is then $o(1)$ per root in the slot norm. In the A column,
replacing the calibration vector by $v_+$ uses
$\mathsf G_T v_+-v_+=o(1)$ in that argument. Replacing the profile
by its root value costs $o(1)$ by the test norm and
$b_0^2/n\to0$. In making this last assertion the constant test
is on the lifted descendants, and one can spend a cover unit for
their diameter. For winding supports use the output tail and
keep the actual periodic or antiperiodic tests. All these
errors are after fixing $h$. By Band (10) the corresponding
errors in (2) are bounded by $C_{L,h}o(1)$ using the full $n^8$
count. The same proof for a joint increment of total cost
$o(a_0^8 n^8)$ includes its scalar, and the unmarked exponential
minus one has cost $o(1)$ by the unmarked estimate
$n^4 w_0\to0$. **No bound of size $o(1)$ on the higher-slot
part of the A column entered the argument.**

After these choices the terminal lower bound with the actual
two insertions is at least $A(U)a_0^8 h^{-4}\lambda_f\lambda_g$
before the common scalar. Thus (3) of Undivided pair follows with
its other hypotheses and the present bounded-column inputs in
place of the higher-slot smallness in assumption 2 there. The
same implication holds for Pair (10) on the magnetic patch.
This avoids the additional variable-step analogue of the
fixed-ratio long-term recurrence requested in Variable pair §4.
It does not establish Columns, the physical bare normalization,
the comparison of the complete marked arrays between different
spin signs, or the Ward errors in Undivided pair (1).

## 5. A second estimate on the column itself

For comparison, under the **linear** estimates of Columns §2
one also gets a direct bound on the part outside short regular
two-slot terms on the first plateau. This uses just the step
$1\to0$. Put $L=L_1$ and take the two initial indices equal.
Use a constant test on the child column $D_1^{(3)}$. Subtract
a compact right inverse of its reading, as in Fields (5), chosen
purely in two slots. Work with the weight-three charge-two
component. Both terms have bounded norms before $L$ and their
difference has zero readings below weight four. For this
difference the first line of Columns (2) at $w=4$ gives
$C_j L^{-4}$ on the **whole** output. Average over the children
as in Columns (4). Right multiplication by the inverse of the
weight-three matrix costs at most $C_j L^3$ by Columns (5).
There are no lower field or profile terms at this minimal weight.
Hence the difference costs at most $C_j/L$ in the normalized
column.

For the compact representative use the reduction step in the
proof of Columns (2). The nonprincipal and restored-indicator
terms have bound $L^{-j-2}$ after delay, and the contracted-pair
terms have bound $C_j L^{-j-3}$. The length tails
$C'_j(1+b_1)^{C'_j}e^{-c'_j b_0}$ can be made smaller than
$L^{-j-2}$ at the initial step. The remaining principal term
with both ends open is short regular, by the strict cover
condition in that proof. Link dependence does not change the
number of slots. Thus projection away from short regular
two-slot entries has norm at most $C_j/L$ after normalization,
uniformly in the finer depth. This second argument uses the
individual occurrence estimates in the proof of Columns.
It gives a chosen small fixed bound by increasing the initial
ratio. It does not give a rate in $x$ at fixed ratio. The
proof of (2) instead works directly at the terminal matrix
element without dividing by the incoming transfer.
