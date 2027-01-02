# How many separated field equations survive?

The calculation concerns a finite-dimensional complex space $E$ of coefficient vectors. A vector in $E$ can carry derivative labels. A finite list of lattice equations and its span in $E$ are different objects. A small linear combination representing zero classically can give an extra line after normalization. We use only the chosen independent columns.

The sources at `4bdfc2e66e84f2767eaf084ee90b821a5eedc810` are the following.

* [Schedule field equations, §3, (12)–(15)](../overlap_adjoint_20261205/overlap_schedule_field_equations_dec26.md#3-null-fields), lines 304–417, blob `674823e519b703f01a1f50f78ac91f3258a65b38`. These lines specify the effective vectors, the two estimates with and without a spectator and the dimension statement.
* [Schedule short distance, §7, (31)](../overlap_adjoint_20261205/overlap_schedule_short_distance_dec26.md), lines 655–702, blob `405ee400d23b32b4ea4bdf69bd671c8a1e94a5e2`. This is the source of the classical tests. Their convergence and the dimension of their common kernel enter separately.
* [Schedule generation, §8](../overlap_adjoint_20261205/overlap_schedule_generation_dec26.md), lines 575–643, blob `702d2bc52d65bc6a58f90f4540b00a5fa5a1c3b1`. This is where the moving spaces and the classical quotient enter a common list of approximations.

## 1. One array and a finite test for the dimension

For each [experiment](TargetThinRank/Experiment.lean) $i$ fix a finite family of rows, a complex-linear coefficient map on $E$ and a spectator $w_i$. Write $D_i(x)$ for the prescribed combination of the rows. The spectator is separated internally and every constituent of every row can precede it as a separated word. Set

$$
 f_i(W)x=W(D_i(x)w_i)-W(D_i(x))W(w_i),\qquad
 F_i(W)=\frac{f_i(W)}{1+|W(w_i)|},\qquad H=\bigcap_i\ker F_i(W_0).
$$

The scaling leaves the common kernel unchanged. All products retain their written order. The [array readings](TargetThinRank/Raw.lean) at $k=(u,v)$ are $W_k=X.\mathrm{value}\ c\ \beta\ (\psi u)\ (\varphi v)$. For each fixed row the cutoff and period hypotheses give $F_i(W_k)\to F_i(W_0)$ in operator norm. Indeed separation holds eventually in the selected period. The limits apply to finitely many words and the linear combination uses fixed coefficient functionals. The denominator is always at least one. The [filter](../target_thin_null_20270102/TargetThinNull/Order.lean) means that for all sufficiently large $u$ the assertion holds for all sufficiently large $v$, with the inner threshold allowed to depend on $u$. No diagonal schedule is imposed.

Here is the finite detection argument. Choose a finite set $s$ minimizing the dimension of its common kernel. Adding any one further observation cannot lower that dimension. Inclusion and finite dimensionality show that the kernel of $s$ already equals $H$. Fix a complement and let $\Pi$ denote projection onto $H$ along it. The linear map $x\mapsto x-\Pi x$ factors through the finite measurement map on $s$, since both vanish on $H$. Extend the resulting decoder from the image to the entire finite coordinate space. Its norm gives some $C>0$ such that

$$
 \|x-\Pi x\|\le C\max_{i\in s}|F_i(W_0)x|.
$$

For the empty set take the coordinate norm to be zero. Thus, for each $\delta>0$, eventually **every** plane $Y$ on which $|F_i(W_k)x|\le\delta\|x\|$ for $i\in s$ satisfies

$$
 \|x-\Pi x\|\le 2C\delta\|x\|\quad (x\in Y).
$$

In particular $\Pi|_Y$ is injective when $2C\delta<1$. See [detection](TargetThinRank/Detect.lean), [decoding](TargetThinRank/Decode.lean), [the width estimate](TargetThinRank/Width.lean) and [the rank certificate](TargetThinRank/Rank.lean).

Write $I$ for the unnormalized integral on this same grid and $Z_{\mathrm{vac}}=I(1)$ for its vacuum. The matrix of field normalizations in the Lean array has a separate role. The [integral criterion](TargetThinRank/Residual.lean) says that $\dim H\ge\nu$ holds exactly when the following test succeeds for every finite $s$ and $\delta>0$. For cofinally many periods, at cofinally many cutoffs, there must exist **one** plane $Y$ of dimension at least $\nu$ such that for every unit $x\in Y$ and $i\in s$ there is a scalar $z$ with

$$
 |I(D_i(x)w_i)-z I(w_i)|\le\delta|Z_{\mathrm{vac}}|,\qquad
 |I(D_i(x))-z Z_{\mathrm{vac}}|\le\delta|Z_{\mathrm{vac}}|.
$$

For sufficiency subtract the second error times the normalized spectator from the first, normalize and use the scale in $F_i$. The rank certificate applies to one such finite set and tolerance. For necessity take $Y=H$ and $z=W_k(D_i(x))$. The unscaled connected rows converge in operator norm, so the first error passes uniformly on the unit sphere of $H$, and the second vanishes. This proof permits a different $z$ for each reading. It would fail with a different plane for each reading.

## 2. Obtaining the lower bound from actual rows

On grid $k$ let $C_{ki}$ be the chosen $\nu$ comparison columns and $P_{ki}$ continuous extractors. Eventually the norms of the extractors are bounded by $B\ge 0$, the diagonal reads one, later columns read zero and earlier entries have modulus at most $B$. Suppress $k$ and set $D=\|\sum_i a_i C_i\|$. Then

$$
 |a_j|\le B\left(D+\sum_{i<j}|a_i|\right),\qquad
 D+\sum_i|a_i|\le(1+B)^\nu D .
$$

The second inequality follows by adding each coefficient to the preceding partial sum. This gives a lower bound $(1+B)^{-\nu}$ relative to the coefficient maximum norm. If each $U_{ki}-C_{ki}$ tends to zero, then the sum of their norms tends to zero and the effective synthesis has at least half this lower bound eventually. For any invertible $L_k$, the [preimage plane](TargetThinRank/Effective.lean)

$$
 Y_k=L_k^{-1}\operatorname{span}\{U_{ki}\}
$$

therefore has dimension $\nu$. Every $x\in Y_k$ has $L_k x=\sum_i a_i U_{ki}$ with
$\|a\|_\infty\le 2(1+B)^\nu\|L_k\|\|x\|$. There is no uniform bound on $\|L_k^{-1}\|$ in this argument. The zero-dimensional case uses the empty family. The [triangular induction](TargetThinRank/Triangular.lean) and [column evaluation](TargetThinRank/Extract.lean) explain the price of the expansion.

Here is the analytic hypothesis [onRows](TargetThinRank/Source.lean). Fix an observation. For each sufficiently late selected period there are $A\ge 0$, $K\in\mathbb R$ and $d>0$ such that at all sufficiently fine selected cutoffs the following holds for every unit vector with the expansion above. Put $y=N/p$ on this grid. With the spectator insertion denoted by $O$ and the packed row by $D$, one needs tame $R,G$ and a scalar $s$ with

$$
 D=R-G-s1,\qquad I(R)=0,\qquad
 |I(RO)|\le A y^K e^{-dy}|Z_{\mathrm{vac}}|,
$$
$$
 |I(GO)|,\ |I(G)|\le A y^{-1/20}|Z_{\mathrm{vac}}|.
$$

In (13), $G$ here corresponds to the remainder after its own scalar subtraction. The fitted scalar $s$ can be large. Taking $z=-s$ in the two tests cancels that term exactly. The errors are $I(RO)-I(GO)$ and $-I(G)$, respectively. Both bounds are needed. Constants can depend on the fixed observation and period. At that period $y$ tends to infinity, so both normalized errors tend to zero.

An [adapted orthonormal basis](TargetThinRank/Directions.lean) of $Y_k$ meets the coefficient bound. The basis estimates extend to the unit ball by expansion and a finite sum. Taking a common tail over finitely many observations gives [finite_planes and field_lower](TargetThinRank/Lattice.lean). Each experiment can have its own constants and scalar. All use the same $Y_k$ and the same vacuum.

## 3. Upper bound, direction test and recovery

Fix a basis $b_j$ of $E$. At level $q$ let $\rho_q$ be an invertible linear change of coordinates. For each classical test $t$ choose a finite weighted list of experiments. The list and weights may depend on $q,t$. The [short-distance input](TargetThinRank/Pair.lean) requires two limits evaluated on $\rho_q^{-1} b_j$. The weighted sum of full readings converges to $F^0_t(b_j)$ and the weighted sum of disconnected products converges to zero. Subtraction and the finite basis imply operator-norm convergence of the corresponding connected functionals to $F^0_t$, for each fixed $t$.

Those functionals vanish identically on $\rho_q H$, since they sum actual connected readings of members of $H$ after undoing $\rho_q$. Thus the finite detection argument gives
$\dim H\le\dim H^0$, where $H^0=\bigcap_t\ker F^0_t$. The induced inequality for quotient dimensions goes in the opposite direction. Moreover, if $q_j$ is strictly increasing and unit vectors $x_j\in\rho_{q_j}H$ converge to $x$, then every $F^0_t(x)=0$. This is exactly the [direction test](TargetThinRank/Upper.lean) used downstream. It requires no uniform convergence over the classical tests.

With the additional classical calculation $\dim H^0=\nu$, the lower and upper bounds give [equality](TargetThinRank/Equality.lean). To recover an interacting vector, fix a complement to $H$ as in §1. For small enough $\delta$ and late grids, $\Pi|_{Y_k}$ is injective and the dimensions agree. Its inverse $J_k$ is linear. With $\eta=2C\delta<1$ we have

$$
 \|J_k x-x\|\le\eta\|J_k x\|\le\frac{\eta}{1-\eta}\|x\|.
$$

This proves recovery to any prescribed tolerance simultaneously on $H$. The order of selection permits the cutoff threshold to depend on the period. It makes no assertion about every path to infinity in the two grid indices.

For a [further observation](TargetThinRank/Companion.lean), take a tame lattice row linear in $x$ and a tame spectator whose mean converges. Require convergence of their connected pairings on the same basis to a functional $g$, and the [two remainder estimates](TargetThinRank/Attached.lean) on the unit vectors of the very same $Y_k$, now to arbitrary accuracy. Appending this functional gives a common kernel of dimension at least $\nu$ contained in $H$. Hence $g$ vanishes on $H$. This method allows internal coincidences within the new spectator when those additional limits and estimates can be proved.

## 4. Which hypotheses leave the generation theorem?

The [profile registration](TargetThinRank/Profile.lean) fixes a lower polynomial, raw rows and coefficients before varying the spectator. For each admissible spectator it then provides an experiment and a linear map $F$ into the coefficient list. At the requested vector $v$, $Fv$ is the previously chosen list. At every argument the experimental row is the combination specified by $F$. These quantifiers matter. A family of scalar equalities with coefficients fitted anew for each spectator would not give one polynomial.

For $v\in H$, [nearby](TargetThinRank/Nearby.lean) supplies $y\in Y_k$ with $\|y\|\le 2\|v\|$ and $Fy$ as close to $Fv$ as requested. By [homogeneity](TargetThinRank/Homogeneous.lean) and [control on bounded subsets](TargetThinRank/Control.lean), the same source bounds apply to $y$, allowing the constants to change. For $v=0$ use the zero row directly. This gives the estimate needed by the donor's first-position equation. The [registration at a passing level](TargetThinRank/Registry.lean) requires profiles on all coefficient vectors, so they can subsequently be specialized to the recovered null directions. The other column estimates and the partition of the test remain in the hypothesis.

The [bridge](TargetThinRank/Bridge.lean) instantiates the previous sparse theorem with $H^0$ and $\rho_q H$. Equality of dimensions, the direction condition and the null-column test are derived. The spanning assertion modulo the projected classical kernel remains explicit. Taking the comparison before the projection allows loss of rank in the top component. With the remaining hypotheses of [from_lattice](TargetThinRank/Root.lean), this proves the fitted polynomial test, finite dimensionality and approximation by the first subspace, with

$$
 \dim(\mathrm{first})\le 26+\dim(\mathrm{lowSpan}\,G).
$$

**Boundary of the result.** The theorem needs the same selected array, bare identification and null reference, the quotient and its symmetries, the laws and limits, and the fitted seeds. Its [rawSparse](TargetThinRank/Inputs.lean) hypothesis requires the actual comparison columns, the estimates of §2, the two classical limits of §3, the classical dimension calculation and the measured registrations above. For the physical interpretation one must also show that the experiments test the required family of fields. Finite detection is existential and gives neither a computable menu nor uniform constants over varying physical input data. The proof does not construct the missing interacting estimates or all the fields of `OneInputs`.
