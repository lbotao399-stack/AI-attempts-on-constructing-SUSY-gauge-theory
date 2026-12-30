# The two choices of observer on the physical law

Use [Start §§1–3](../mass_gap_d01_vanishing_sea_mass_20261229/start.md)
and [MovingObserver](../overlap_adjoint_20261205/MovingObserver/README.md)
with their hypotheses, including the named startup, marked
integration, trajectory, index and concentration results.
Use the same reference fit, delay and
[local prescription](../mass_gap_d01_common_residual_trajectory_20261229/limits.md).
The two uses of an original observation below have different
scales. The growing near-microscopic product controls the
kinetic angle. The slower one removes part of a sharp array
with a small first-moment cost. Neither use assumes that
a fixed physical roster captures every fine low mode.

## 1. The tagged measures

Fix a period $d$ and retained stop $s$ above all fixed
readings in use. Take periodic Wilson links and the smooth
collar, trivial imposed center, angle zero, four AP spin
axes and one adjoint Majorana, in the original physical units.
The old rows are the actual $B_s=B_{s,N}$, in paired order.
Use $x=x_N$, $a=a_N$, $q=a/x$, $\beta=\beta_N\le C_J x$,
$m=a\rho>0$, $\rho=L^{-\lceil\sqrt u_*\rceil}$ with
$u_*=\lceil N^\theta\rceil$ on a terminal plateau $J$.
Write $P_N$ for varying polynomial bounds there. A rapid
error is smaller than every fixed inverse power of $1+N$.

Use [Pairs](pairs.md) and the joint measure of a draw and
an old tag $I$, with $|I|$ of parity $b$,

$$
       d\lambda_b(\omega,I)=p_I(\omega)\,d\pi_m(\omega),\qquad
       T_e=1,\quad T_o=m/q=x\rho .
$$

Here $e,o$ denote even and odd. The positive complete sums
$F_e,F_o$ have $\int F_b\,d\pi_m\le C_J T_b$. Also
$F=F_e+F_o$ dominates the entire unscaled retained vector
norm in vacuum units. These are the
[positive source bounds (1)–(3)](../mass_gap_u08_filtered_exterior_rows_20261229/columns.md).
They include the saturated mass contributions on every
index stratum. The normalized measure used below is
$\lambda_b/T_b$, of bounded mass. We never divide by
$\int F_o\,d\pi_m$, which could be zero.
At fixed $s,d$, $l$ is fixed, $R^2\le aP_N$ and
$F\le P_N\rho^{-K}$ by the counting norms and $\|K\|\le1/m$.
Here an exponent $K$ in an error bound is a fixed number,
independent of the cutoff.

## 2. Compressed low vectors through the growing physical product

On the actual shared event of
[Angle](../overlap_adjoint_20261205/MovingObserver/angle.md)
and [Sources](../overlap_adjoint_20261205/MovingObserver/sources.md)
use the same $B=B_{t,N}$,
$t=N-\lfloor\gamma\log x/\log L\rfloor$,
$h=a^{511/512}$ and $\varepsilon=x^{-16\gamma}$.
Both [Graph (3)](graph.md) and the reading estimates of
[Heights §2](heights.md) hold there. The exceptional
$\pi_m$-probability is at most $a^{1/256}$ eventually.
The literal product $B_s=B_{s,t}B$ implies
$\ker B\subseteq\ker U_I$ on every tag. The same reading
fixes every earlier retained row exactly.

By [Pairs (4)](pairs.md), after integration

$$
   \int \alpha_I^2\,d\lambda_e\le P_N,\qquad
   \int \alpha_I^2\,d\lambda_o/T_o\le P_N\rho^{-2}.                \tag{1}
$$

For example, for odd tags the extra factor is at most
$C_J a P_N/(m T_o)$. Take the threshold
$t_* = a^{-1/2048}$ for $\alpha_I$ and the kinetic height
$b_*=a^{1023/1024}$. By Pairs (5) the rejected mass
under **each** $\lambda_b/T_b$ is bounded by

$$
       a^{1/1024}P_N\rho^{-2}+a^{1/256}P_N\rho^{-K}.              \tag{2}
$$

For the second term absorb $1/T_o$ by one further inverse
power of $\rho$. For every remaining tag
$t_* b_*/h=a^{1/2048}$ and $m\le b_*$.
Thus **simultaneously on the entire compressed low plane**
at kinetic height $b_*$ the squared loss in normalized
observation is at most
$2\varepsilon+4a^{1/1024}$. Its complex dimension plus
$2|I|$ is at most $\operatorname{rank}B$ eventually.
Every invisible compressed vector pays the lower bound
[Graph (5)](graph.md) with $t=t_*$.
These include zero modes created by the compression.
On the original good event the integrated angle deficit
also follows without the $\alpha_I$ cut from Graph (6)
and (1). See [Stage](Stage.lean), [Eligible](Eligible.lean)
and [Conclusion](Conclusion.lean) for the finite and integral
implications with their hypotheses.

For the ordinary rows of any prescribed list, the products
of the two row norms in [Heights (5)](heights.md) are at
most $aP_N$. The changed line thus costs
$P_N a^{1/512-1/2048}$ and every unchanged one costs
$P_N/\rho$. On either exception use the latter crude
bound on both lists, by (2) of Heights and the bounded
reading on the bad event. Equation (2) pays any fixed
number of such factors. Thus the sum of absolute changes
of the additional centered word is rapid under either
$\lambda_b/T_b$, even summing the estimates over
individual matchings. This also follows by integrating
the single factor $\alpha_I$ in Heights (5) using (1).

The unscaled coefficients here have the exact complete
block prefactor $p_I$. For physical centered arguments
keep the factor $\sqrt{1-m}$ on every slot, including the
corresponding complete pairs when used as physical arguments.
Raw unit contacts between added ordinary slots cost
$aP_N$ by Cauchy–Schwarz over the heights. Keep the
incident equation action, self-pair subtraction and
birth coefficients as in
[Paths §§2–3](../mass_gap_d01_vanishing_sea_mass_20261229/paths.md).
For these **changes** their fixed polynomial envelope is
harmless. Use the result on the surviving ordinary slots
of each contact pattern. The old complete block describes
the positive tags with their centered, uncut convention.
No splitting of a cancelled incidence or implicit raw
contraction into that block is asserted.

## 3. Native two-height oscillation under each tag measure

Now apply [Heights (7)](heights.md) on the original full
fine space without changing the occupied rows.
Let $r=q x^\delta$ with $\delta$ fixed, of either sign,
and use $u=1/r$. Use the sharp comparison rows of
[Values §2 (4)](../overlap_adjoint_20261205/CriticalHeights/values.md)
with $\eta=1/(4J)$. For each old tag take $T_I$ to be
the corresponding comparison sublist. By
[Columns (1)](../mass_gap_d01_vanishing_sea_mass_20261229/columns.md)
and [Source §§2–3](../mass_gap_d01_vanishing_sea_mass_20261229/source.md),
for the full comparison $T_s$ we have

$$
  \|T_s\|_{\rm HS}^2\le C_J q x^\eta,\qquad
  m\int\|(B_s-T_s)K\|_{\rm HS}^2\,d\pi_m
       \le P_N L^{-u_*/4}.                                        \tag{3}
$$

For the second bound take all the chiral coordinate rows
in the estimate $p_m m\|fK\|^2=P_m(f)\le P_{m,s}(f)$.
Discard the set where
$\sqrt a\|(B_s-T_s)K\|_{\rm HS}> L^{-u_*/16}$.
Its probability is at most $P_N\rho^{-1} L^{-u_*/8}$.
On the remainder (6) of Heights holds with
$V_0\le C_J u\sqrt{q x^\eta}$ for each fixed $\delta$.
Use outer comparison arguments with
$S_0=\|X\|\|Y\|\le C_J q x^\eta$.

For $v_I$ of Heights (7) or anything dominated by it,
integrate with the original law on this set. Then

$$
 \int v_I^2\,d\lambda_b
    \le C_J(q u)^2 x^{3\eta}/T_b .                               \tag{4}
$$

Indeed the two terms after division by $m$ cost at most
$C_J (q u)^2 x^{3\eta}(T_b+(q/m) T_{\bar b})$.
For even tags the quantity in parentheses is two.
For odd tags it is $T_o+1/T_o\le2/T_o$ eventually.
This proves (4). The factor $1/T_o$ for the odd **second**
moment is essential in this argument.

To restore any fixed old ordinary argument $v$ use the
first bound of Heights (3), with the error in the left
argument, or its right analogue. On the good event
$\|(v-\widetilde v)K\|\le C L^{-u_*/16}/\sqrt a$
for bounded retained combinations. Their partner costs
$\sqrt a P_N$, so (1) makes the change rapid even in
the second moment. The same conclusion for prescribed
elementary measured rows with zero comparison follows
using the inverse-square estimate of
[Paths §1](../mass_gap_d01_vanishing_sea_mass_20261229/paths.md)
and a further Markov cut at a fixed smaller positive power
of $a$ on $\sqrt a\|vK\|$. On exceptions use Heights (2).
The pointwise bounds $P_N\rho^{-K}$ for the values and
$F$ are paid, including after squaring and dividing by
$T_o$, by the explicit error rates of
[Start (2)](../mass_gap_d01_vanishing_sea_mass_20261229/start.md).
Thus for every tagged event $A$,

$$
   \int_A v_I\,d\lambda_b
    \le x^{-\delta+o(1)}
             \sqrt{\lambda_b(A)/T_b}.                             \tag{5}
$$

Use Cauchy–Schwarz, absorbing rapid terms before taking
the square root. This includes arbitrary two-height masks
with the stated oscillation at the joint origin. In
particular $\delta=1$ uses the physical height $c/a$.
For a fixed contact multiplier one may replace the
numerator $\lambda_b(A)$ by its integral of the squared
modulus on $A$. The corresponding total is at most
$C_J T_b$ by
[the odd-weight contact estimate](../mass_gap_u08_filtered_exterior_rows_20261229/transfer.md).
The first moment in (5) is under $\lambda_b$, without
an additional division by $T_b$ on the left.

## 4. A true finer roster in the low remainder

Choose a second, fixed stop $j\ge s$ and the **whole**
actual $W=B_{j,N}$, with all pairs. Take $j$ fixed in
the following estimates before the final selection. The
new-pair terms of [Reconstruction (2)](reconstruction.md)
satisfy

$$
  \int\sum_{|I|\in b}\sum_k p_{I,k}\,d\pi_m
                  \le C_{s,j,d,J} T_{\bar b}.                      \tag{6}
$$

Here is one proof that needs no joint partition fit.
$B_s=B_{s,j}W$ with a bounded lower finite product at
fixed $s,j$. Write its rows in the uncut coordinates at
$j$. Each $p_{I,k}$ is then a bounded combination of
coefficients of the unscaled vector at $j$. Repetition
gives zero, and each surviving component has total chiral
charge $2(|I|+1)$ modulo four, since each pair has equal
chirality and the lower substitution preserves it. Its
absolute value is bounded by the corresponding norm.
Apply the **separated parity bounds (3)** of
[the positive source calculation](../mass_gap_u08_filtered_exterior_rows_20261229/columns.md)
at $j$, not a bound on $F_j$ alone. The number of old
subsets and of new pairs is finite here. This proves (6)
even at $j=s$. For a different choice of moving strengths
the [dense profile estimates (1)–(2)](../mass_gap_actual_slow_dense_profile_and_protected_noise_occurrence_20261230/B1/U1-851-actual-dense-weak-moving-paired-profile-source-and-direct-cells-dec30.md)
also supply (6), up to a subpower, for their attenuated
roster. They do not give an arbitrary unattenuated growing
roster with uniform constants.

For the fixed $W$ use (3) also at $j$, with $S=T_j$.
Use the same cut for the two comparisons. For the true
sharp upper cut in Reconstruction take
$r=q x^{-\delta_0}$ with fixed $\delta_0\ge0$, $u=1/r$.
Taking $\delta_0=0$ is allowed. On the remaining set
Reconstruction (4) gives

$$
       L_0\le C_J u\sqrt{q x^\eta},\qquad
       M_0\le C_J u q x^\eta.                                     \tag{7}
$$

Indeed the term with the original $R\le\sqrt a P_N$
is multiplied by the inverse error at $j$. In particular
it is bounded by $P_N L^{-u_*/16}$. There is no sharp
uncut norm estimate on $W$ in (7).

Take gain $g=q^{-1/2}$ in Reconstruction (5), or a
sharp singular cutoff at $\tau=\sqrt q$. In either case
$\zeta\le q^{-1/2}$ is enough and
$u'\le C_J u x^{\eta/2}$, $V'\le C_J u\sqrt q\,x^\eta$.
Insert (6) and (7) in Reconstruction (2). The last term
after dividing by $m$ costs at most
$C_J q^2 x^{2\eta} q^{-1} T_{\bar b}/m$.
It is bounded by $C'_J x^{2\eta}/T_b$. The other two
terms are bounded by $C'_J x^{2\delta_0+4\eta}/T_b$
as in (4). Thus, for the displacement
$D_I=V(K_I-P K_I P^\dagger)$,

$$
 \int D_I^2\,d\lambda_b\le x^{2\delta_0+o(1)}/T_b,\qquad
 \int_A D_I\,d\lambda_b\le
           x^{\delta_0+o(1)}\sqrt{\lambda_b(A)/T_b}.               \tag{8}
$$

The same estimate holds for the power $P^k$ when
$k=x^{o(1)}$, by Reconstruction §4 with the additional
subpower in $\zeta$. No new observation or fitting is
used in the iteration.

For clarity, restoring the original outer arguments in
(8) involves a small additional step since $P$ need not
commute with $K$. The full term uses (3) of Heights as
in §3. For the second term let $E=1-H$. Then $P=EPE$,
$P-E$ has rank at most the number $r_W$ of rows of $W$,
and likewise for the stated powers by Reconstruction §4.
The difference of $P K_I P^\dagger$ and $E K E$ has
rank at most $2r_W+2|I|$ and operator norm at most $2/m$.
Consequently by Heights (1) its full two-height sum, with
the preserving term restored, costs at most

$$
    (1+2\sqrt{2r_W+2|I|})\|E X\|\|E Y\|/m .                     \tag{9}
$$

On this low range $\|K^{-1}E\|\le m+2r$ eventually,
by the skew kinetic representation in Graph §1.
Here the inverse is restricted to the range of $E$.
Thus $\|(v-\widetilde v)E\|\le(m+2r)\|(v-\widetilde v)K\|$.
Use this in (9) with either changed end, the estimate of
§3, and $r/m\le 1/(x\rho)$. The result is rapid in
the required moments. On the exceptional sets the crude
bound (9) suffices at fixed $j$, as does Heights (2).
This proves (8) for the stated original ordinary slots.

## 5. Physical profiles and selection

The exact profile identity of
[the signed subset expansion (1)](../post100_actual_physical_source23_20261230/D01/U08-1716-actual-odd-subset-direct-height-cells-and-two-extra-compressed-pair-source-dec30.md)
is $F K_A=\sum_I p_I K_I$ with
$K_A=K-KB_s^\dagger(1+B_s K B_s^\dagger)^{-1} B_s K$.
One can also expand the exponential of the original signed
complete two-forms first and apply Pairs §1 to each
coefficient. Both evaluations keep the original unscaled
vacuum. Because the residual $P$ is common to every old
tag on the draw, (8), triangle inequality and the domination
$N_*\le F$ yield

$$
  \int N_* V(K_A-P K_A P^\dagger)\,d\pi_m
           \le x^{\delta_0+o(1)}.                                \tag{10}
$$

The same conclusion holds for the indicated powers and
with any fixed permitted contact by (8) and §3.
In particular the critical scale $r=q$ incurs only a
subpower. There is no change of the probability law in
this calculation. The term $P K_A P^\dagger$ on the
original two-height array is **still present**. Its
unweighted absolute variation is not bounded by (10).

All norms, Gram inverses with their stated conventions,
whole projections and finite sums are Borel on the
prescribed histories. The inverse used in the regularized
choice is nonsingular everywhere. In (4) and (8) one may
use the witnesses only on the good set and the zero cost
on its complement before adding the separate error there.
[Record](Record.lean) and [ViewLaw](ViewLaw.lean) implement
this option for (8).

At each plateau collect the finite choices of periods,
retained stops, degrees and budgets before selecting the
cutoffs as in
[Selection](../mass_gap_d01_vanishing_sea_mass_20261229/selection.md).
Allow all constants for that list at cost $x^{1/J}$
and require the rapid losses after the indicated crude
factors at most $x^{-J}$. For fixed exponents in the radii
it suffices to impose the bounds through $|\delta|\le J$.
This explains $x^{o(1)}$ in the sense of every fixed
positive power eventually. Alternatively include a
successively larger **finite** $j$ before each new onset,
freezing the prefix through $j$, with $j-s=o(\log x)$,
$r_W=x^{o(1)}$ and every one of its constants within
the same budget. This gives a diagonal choice with
$j\to\infty$ in (8)–(10). There is no assertion for a
prescribed growing sequence of unattenuated rosters or for
the near-microscopic $t$ of §2 in place of this $j$.
The physical cutoff limit is taken before the local
period limit. All conclusions retain the hypotheses of the
cited physical trajectory.
