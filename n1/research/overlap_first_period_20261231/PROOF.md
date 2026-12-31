# One magnetic point and the choice of energy

## 1. The input that survives reindexing

Use the [original family](../lattice_gap_dag_20261229/LatticeDag/Energy/Family.lean), the [two partition formulas](../lattice_gap_dag_20261229/LatticeDag/Split/Partition.lean) and the [same coupling shift](../overlap_energy_selection_20261231/SlopeSelection/Seven.lean). These are the lattice quantities of [Vacuum energy](../overlap_adjoint_20261205/overlap_vacuum_energy_zero_dec26.md), Lemmas 1–3 and (15)–(17). We work with the Lean conventions, including cutoff index zero. Write $I=[a,b]$, $h=C_1>0$, $a+4h\le b$, $J=[a+h,b-h]$, $d=\ell K>0$. Set

$$
 V_j=L_j^4=3^{4j},\quad
 D_{j,N}=e^{-w_{j,N}}Z_A,\qquad P_{j,N}=e^{-w_{j,N}}Z_P.
$$

At real couplings in $I$, both functions are strictly positive at every cutoff. This uses the actual [magnetic vacuum theorem](../overlap_magnetic_vacuum_20261231/MagneticVacuum/Strict.lean). At complex couplings we use the formulas with the same holomorphic scalar and the same bare coupling for both functions. The uniform upper bound on the disk is $\exp(MV_j)$.

We give two routes. The direct one starts in Section 2 from

$$
 \exists A\ \forall i\ \forall^{\rm late} N\ \exists x\in I,\qquad
 P_{id,N}(x)\ge e^{-A V_{id}}. \tag{1}
$$

The optional derivation in Section 4 uses the old scalar shift estimate and one starting box. Neither the derivation nor either of its extra assumptions enters the direct route.

## 2. Getting both lower bounds on the same box

Fix $j=id$ and write $u=e^{-A V_j}$. We claim that for all sufficiently large $N$ some $y\in I$ has $P_{j,N}(y)\ge u/2$ and $D_{j,N}(y)\ge u/2$. The twist bound of Lemma 2 is pointwise in the coupling. Applying it directly to the moving point in (1) would exchange quantifiers.

If the claim fails, take an increasing sequence of failed cutoffs where (1) holds. Choose witnesses $x_N$ there. By Montel take a subsequence of the magnetic functions converging locally uniformly on the disk, and then one along which $x_N\to y\in I$. The limiting function at $y$ has modulus at least $u$. At the **fixed** point $y$ the magnetic reading is eventually greater than $3u/4$. The twist inequality at $y$ with error $u/4$ now gives the claim. This is [simultaneous](FirstPeriod/Common.lean).

Since $V_j\ge1$, increasing $A$ to $|A|+1$ pays for the factor of two. At $i=0$ use the minimum of the two positive readings at $a$ on the finitely many remaining cutoffs. This enlarges the constant once, independently of $i$. Thus for some $A'\ge0$ the predicate

$$
 G(i,N)\ \Longleftrightarrow\
 \exists x\in I,\quad \min(D_{id,N}(x),P_{id,N}(x))\ge e^{-A' V_{id}}
$$

holds at every $(0,N)$ and eventually in $N$ for each fixed $i$. See [Prices](FirstPeriod/Prices.lean). It would be unjustified to take a maximum of the thresholds over all $i$.

## 3. Completing the model on finitely many cutoffs in each row

The [selection theorem](../overlap_energy_selection_20261231/PROOF.md) asks for estimates on all rows and cutoffs. For each $(i,N)$ list its predecessors down to $(0,N+iK)$, subtracting one row and adding $K$ at each step. Call a pair safe if $G$ holds there and at every predecessor. Take the highest safe pair $(t,m)$ on this list. The [recursive definition](FirstPeriod/Prefix.lean) treats the base pair as safe by construction.

* For fixed $i$ the list has fixed finite length. For large enough $N$, $(t,m)=(i,N)$.
* At adjacent pairs $(i+1,N)$ and $(i,N+K)$ the two selected pairs are either the original adjacent pairs or identical. In fact, if the higher pair is safe, then so is its immediate predecessor. Otherwise the recursion simply passes to that predecessor.

In [Rows](FirstPeriod/Rows.lean) use period step one, cutoff step $K$ and target volume $V_{id}$. Copy $D,P$, the bare coupling and the entire real ratio function from **one** original pair $(td,m)$. The ratio is a function of the bare coupling before evaluation. This matters for its logarithmic derivative.

Here is the verification of all restricted-family inputs, formalized in [Bounds](FirstPeriod/Bounds.lean) and [Model](FirstPeriod/Model.lean).

1. The interval, disk and geometric constants are unchanged. Volumes increase by $3^{4d}\ge81$. Since $t\le i$, replacing $M$ by $|M|$ gives the upper bound in volume $V_{id}$. Nonnegativity of $A'$ gives the lower bounds in the same volume.
2. Bare derivatives, both real slope bounds and the two real partition identities pass from the very same pair. The original ratio matches the quotient because the common scalar cancels. In the adjacent case the sizes agree by the lattice identities and the given coupling shift applies. In the identical case take $y=x$. Both cases preserve equality of the unevaluated ratio functions.
3. At fixed $i$ the twist estimate passes by eventual equality in $N$. For any increasing cutoff sequence the vacuum, ratio and energy limits are the original limits at period $id$. This proves the sign condition at bounded deficit since $i\mapsto id$ tends to infinity. The completed model is used only in the analysis of the selection.
4. Intersect the full-measure set of the selection theorem with all prescribed $Q_n$ on the positive-length inner interval. Take one coupling in the intersection. If $q$ is the period sequence returned by selection and $z$ the further bounded-deficit subsequence there, use $p(i)=d\,q(z(i))$ and the one cutoff sequence $c$. These are strictly increasing. The limit at each retained period is unchanged. Relaxing the deficit bound $B$ to $B+1$ gives the original eventual vacuum lower bound. [Choice](FirstPeriod/Choice.lean) and [Restore](FirstPeriod/Restore.lean) deliver the two conclusions on this one trajectory, with the original $w$.

The two [post-selection arguments](FirstPeriod/Existence.lean) for direct scalar data and the two for averaged coefficients therefore use precisely the old programme hypotheses. No field is re-asked on an auxiliary history. The [outer-type comparison](Audit.lean.in) tests all four full signatures after changing just the name of the family record.

## 4. An optional derivation from the first period

Assume the original scalar shift with coefficient $\eta$. Suppose there is no increasing sequence $c$ with $P_{0,c(n)}(x)\to0$ for every $x\in I$. Then there exists $u>0$ such that **every** cutoff admits a point with $P_{0,N}\ge u$. Otherwise choose successively later cutoffs with all the values below $1/(n+1)$. To skip a prescribed finite set, lower the threshold below the positive minimum at $a$ on that set. This contradicts the hypothesis. See [Floors](FirstPeriod/Floors.lean). A positive eventual reading at one fixed coupling implies the hypothesis immediately.

Take $M\ge0$ and
$$
 A=\max\{M+1-2\log u,\ 4(M+|\eta|)+4\}.
$$

A point with $P_{j,N}\ge\exp(-(A-M-1)V_j/2)$ anywhere on $I$ yields an interior point in $J$ with $P_{j,N}\ge\exp(-A V_j)$. Indeed $J$ has at least half the radius of $I$ about the same center. If the second inequality failed everywhere on $J$, the three-lines bound in [Interior](FirstPeriod/Interior.lean) would give an upper bound $\exp(-(A-M)V_j/2)$ at the first point. The extra unit in the exponent makes these bounds incompatible.

At the first period $V_0=1$ and the choice of $A$ gives the required starting value. Given an interior point at $(j,N+K)$, the original shift and slope give a point at $(j+d,N)$ with identical size and identical bare coupling. The raw magnetic integral agrees exactly. The scalar comparison in [Transport](FirstPeriod/Transport.lean) gives a cost of at most
$$
 \eta V_{j+d}+ A V_j\le (A-M-1)V_{j+d}/2
$$
by $81V_j\le V_{j+d}$. Move the new point into $J$ as before. Induction only visits $j=id$ and works at every cutoff. This proves (1) and the two sufficient conditions in [Six](FirstPeriod/Six.lean).

## 5. Why the discarded assumptions cannot simply be recovered

Start with any family, formulas and six estimates. Let $y_i$ be a shift witness for $x=b$ and cutoff zero from period $i+d$ to $i$. Add a nonnegative real constant $D^*_{j,N}$ to the subtraction on each lattice, common to both sectors and constant on the complex disk. At cutoff zero and $j=i+d$ take
$$
 D^*_{j,0}=\max\{0,jV_j+w(y_i,i,K)-w(b,j,0)\}.
$$
At $j<d$ the Lean formula uses truncated natural subtraction and $y_0$ in the same expression. For $N>0$ the cost is zero except that it is $N$ at $j=1$ if $d>1$.

Both functions acquire the same positive multiplier at most one. This preserves the partition bound, twist comparison and formulas. The bare coupling is unchanged. On each retained row and each sufficiently late period the cost vanishes for all positive cutoffs. Thus (1) and the sign pass. But for $i>1$ the shifted predecessor costs zero and the new scalar difference is at least $(i+d)V_{i+d}$. No fixed $\eta$ suffices. If $d>1$, the magnetic function at $j=1$ is at most $\exp(MV_1-N)$ on the real interval, precluding the former small-box condition.

[Renormalize](FirstPeriod/Renormalize.lean), [Invisible](FirstPeriod/Invisible.lean), [Surcharge](FirstPeriod/Surcharge.lean) and [Separation](FirstPeriod/Separation.lean) prove this conditional non-implication using the same raw lattice family. This is a statement about the hypotheses on the energy family. It neither constructs the initial interacting family nor changes its scalar in the proof of existence.
