# Density of separated fields in the completed reflection space

OpenAI Codex, 2027-01-01. D09. Use [cluster](cluster.md)
and the estimates in [jetlimits](jetlimits.md). Compare the
[reflected bound](../../research/overlap_adjoint_20261205/overlap_diagonal_density_norm_dec26.md)
and [local induction](../../research/overlap_adjoint_20261205/overlap_diagonal_density_local_dec26.md).
We retain the identity and every local polynomial,
including classes with the symmetric invariant $d$.

## 1. The numerical part

Use $n,\mathbf n,w_I,v_I,\theta_I,B,M$ of cluster §3.
Fix an open set $\mathcal U$ with compact closure in
positive time, a smaller compact for the rescaled cluster
and all its correcting balls inside $\mathcal U$, and any
finite set of compact completed exterior products $W$
in positive time at positive distance from $\mathcal U$.
Use first tensor tests. Translate the plane and all data
together to a common grid plane for the proof, undoing
that shift in the translation-corrected continuum law.

After choosing the $d_I$ in cluster (4), subtract from
the exponent of that group alone every remaining numerical
coefficient $N_I$ on $\eta_I$ including all original
scalar counterterms at their **original** lifts and Taylor
centers. Use the actual scalar extractions of the changed
placement at lower steps. Here $\eta_I$ is the ordered
product of the source variables. This is a numerical
substitution, independent of all exterior insertions.
It has no effect on the nonscalar recursions. Call the
resulting full coefficient in field order $X_o$.
At fixed $q$ these $N_I$ are bounded independently of the
later cutoff and period. Indeed expand over disjoint
sets of correcting occurrences. Their physical coordinate
changes cost a finite constant at fixed $q$ by short §1
and wick (5). Above and through the step producing $q$
use the summed scalar remainder of extension §3 on
each resulting sublist. For the pending lower original
subtractions, at level $s<q$ the number of possible roots
at cover $b$ is $\le C_{q,s}(1+b)^4$ by the lifted Taylor
centers and descendant diameter. On failed lifts no
Taylor subtraction is used. The cover pays these powers.
For the new lower extractions use just the ancestor and
(4) of cluster at the finitely many remaining steps.
This proves boundedness including singleton numbers at
changed placements.

## 2. Reflected product estimate

We claim that in the ordered limits one can take the
same $X_o$ beside all these $W$, with
\[
                 \|[X_o W]\|\le C_W M^{-v_{\mathbf n}-1/2}.        \tag{1}
\]
The constants are independent of large interior $q$, the
location and the shapes in fixed bounded smooth sets.

Use a fixed allowed cell side $\ell$ with one face on the
chosen plane, containing the supports with margin. Fill
the torus with the reflected images of this cell, using
two groups per cell, the cluster and the whole exterior
if nonempty. Transport each coefficient, sign, placement
and conjugation with its cell. Scalar extraction commutes
with these transformations by signed reflection of the
integration rules. In particular $N_I$ is transported
with the exponent in increasing-source conventions.
No new fit is made in a reflected cell. Put $m_s=M_{0,s}$.
Keep the weights of jetlimits §2 for the exterior with
initial radius $r_*$, $\delta=1/(40p)$ for a fixed maximum
group size $p\ge n$, and fixed large $l_0<q$.
On a subset of the shrinking group put
\[
 \kappa=1/(8n),\quad \rho=c_*M^{-\kappa},\qquad
 \Omega_s(I)=
 \begin{cases}
    \rho^{|I|} M_{\max(s,l_0),q}^{\theta_I-1/8}&s<q,\\
    (\rho M_{q,s}^{-B-1})^{|I|}&s\ge q .
 \end{cases}
\]
Multiply weights across groups. They are submultiplicative
on disjoint unions since two or more lower exponents
on parts sum to at least $2(b_*+5/8)> b_*+9/8$.

Within a group, summing over sets before taking the
root supremum as in jetlimits, the bound at level $s$ is
\[
 g_s\le C r_* m_s^{-2\delta}+ C c_* M^{-3\kappa/4}
 \begin{cases}
 M_{\max(s,l_0),q}^{-1/8}&s<q,\\
 M_{q,s}^{-1}&s\ge q .
 \end{cases}
\]
For the first term use jetlimits (2), for the second
cluster (4) with loss $\kappa/4$. Below $q$ there are
boundedly many possible cells per assigned ancestor.
At and above $q$ the same cover reserve as in cluster
§1 pays for all candidate cells near each root. Both
placements at $q$ satisfy the estimate. Since
$p_s\le C_\delta m_s^\delta$ and also
$p_s\le C P_q^C\max(1,M_{q,s}^{1/4})$ above $q$ with
$C P_q^C$ below, $p_s g_{s+1}\le C'(r_*+c_*)$.

For entries meeting $k\ge2$ groups every connected term
has to reach the support of each. A correcting occurrence
still reads its own profile in the same cell. For $s\ge l_0$
the cover therefore costs $\ge c(k-1)m_s^{19/20}$ by
extension §4. There are at most $pk$ original labels.
After restoring the parent weights, the mixed part $h_s$
is bounded by
\[
 \sup_{k\ge2} L^{Ck}e^{-2c(k-1)m_s^{19/20}}
       \left(C_jL h_{s+1}+
              p_s(g_{s+1}+h_{s+1})^2\right),
 \qquad p_s(g_{s+1}+h_{s+1})\le1/2 .
\]
Here $p_s$ includes the factor for summing the geometric
tail. This is the two-unit reserve of jetlimits §2 with
$L=L_{s+1}$, using submultiplicativity also at $q-1$.
Only the terms internal to the shrinking group are
reassigned at $q$. Every hit in the mixed sum still
has its full set of actual variables and flags. Take
$l_0$ large enough that
\[
 C k\log M_{l_0,s+1}+\log(4(1+C_jL)(1+p_s))
                       \le c(k-1)m_s^{19/20}
\]
for all $k\ge2$. This is possible since $k\le2(k-1)$
and the schedule costs grow subpolynomially in $m_s$.
Induction from zero mixed initial value gives
$h_s\le C(r_*+c_*)e^{-c m_s^{19/20}}$. Indeed the
quadratic term costs at most half the sum under the
smallness condition, which then closes for $r_*,c_*$
small. At earlier levels decrease the constants $r_*,c_*$
finitely many times with fixed weights.

For each mixed scalar restore the weights all the way
to level zero. This costs at most $M_{l_0,s+1}^{Ck}$
for $s\ge l_0$, already paid above. Thus their sum over
roots costs $Cd^4(1+\sum_s m_s^4 e^{-c m_s^{19/20}})$.
The exterior numbers have the bound of jetlimits §2.
All internal cluster numbers cancel by §1 **before**
absolute estimation. The full weighted coefficient
at zero thus costs $e^{Cd^4}$ with the unmarked density,
packing and inverse vacuum of jetlimits §2. By the
weight inequality, recovering the full filled term with
$m_{\rm c}=d/\ell$ gives
\[
 \left(C_W\rho^{-n}M_{l_0,q}^{-\theta_{\mathbf n}+1/8}
              \right)^{m_{\rm c}^4}
 \le \left(C'_W M^{-v_{\mathbf n}-1/2}\right)^{m_{\rm c}^4}.
\]
Here $n\kappa=1/8$. Interior cluster weights are recovered
once per cell regardless of which disjoint replacements
occur.

At each fixed $q$ take further convergent selections of
the finitely many $d_I,N_I$ and coordinate changes, first
in the cutoff at fixed period. The physical expectation
of each subterm already has its limit. At this stage
apply the chessboard inequality with these homogeneous
sums in one cell and its mirror, all others vacant, then
take the square root. This gives the exponent
$1/m_{\rm c}^4$. Next select the coefficients along the
periods. Neither extraction changes the prior distributional
limits. This proves (1). For the exterior, restore the
scalar translation change by expanding on all its sublists.
These coefficients have fixed bounds. No change meets
both groups. For $X_o$ itself use the inverse scalar
exponential of jetlimits (5) to express it in corrected
coordinates at fixed $q$. It deletes nonempty subsets
in all terms except the identity. Hence
\[
       X_o=M^{4-w_{\mathbf n}}T_o+Y_o,                             \tag{2}
\]
where $T_o$ is the original corrected product. Every
term of $Y_o$ is an original completed proper sublist
times disjoint single correcting fields, possibly times
a number. This also accounts for the physical conversion
sign on (2), positive on the unreplaced coefficient.
Their individual coefficients need no uniform limit
as $q$ increases. The exterior can use joint profiles:
the estimates are uniform for unit profiles at the fixed
orders of all exterior sublists. Joint Fourier summation
as in jetlimits §4 gives (1) on these tests. This step
uses the same correcting coefficients for every summand.

## 3. Local approximation

For a smooth compact completed $n$-field product $T$ in
$\mathcal U$, and any of the finite exterior lists above,
we can approximate $[TW]$ in each fixed energy graph norm
by $[EW]$ with the same finite linear combination $E$ of
the identity and separated products in $\mathcal U$,
of length at most $n$ and the prescribed parity.

First use ordinary norm. Tensor tests suffice by norm
continuity from the reflected distribution with joint
profiles. Induct from lengths zero and one. If the supports
split into disjoint compact groups, use disjoint open
neighbourhoods with closures in $\mathcal U$. Apply the
induction to one group with all others included in its
exterior. Then approximate the next with the finite
already selected terms included. Allocate errors divided
by one plus the sum of the absolute coefficients in
previous steps. The exact factorization across gaps
holds by extension §4 and jetlimits (5).

In general insert the partition
$\sum_{u\in\Lambda_q}\varphi((x-u)/a_q)=1$ in each
test **before** its prescribed derivatives, using a
smooth integer partition on a fixed rescaled ball of
radius $A$. Join centers at distances $\le(2A+1)a_q$.
The disconnected choices have separated groups as above.
In a connected choice all offsets from the first center
are bounded in lattice units, giving only $C M^4$ such
tuples on the fixed compact set. All rescaled derivatives
of any needed fixed order are bounded. Choose the balls
of cluster §3 outside the common rescaled ball of these
tuples, still inside $\mathcal U$ when scaled back.
Use (2) at each tuple. Dropping the $X_o$ term costs,
by (1), at most
\[
           C M^4 M^{w_{\mathbf n}-4} M^{-v_{\mathbf n}-1/2}
                                    \le C M^{-1/2}
\]
in total beside all the given exteriors. Every term of
$Y_o$ with fewer than $n$ occurrences uses the induction.
If the length remains $n$, at least one singleton was
replaced on a disjoint support, so the disconnected
argument applies since $n\ge2$. Choose $q$ first for
the displayed error, and only then approximate the
finitely many remaining terms with their fixed coefficients.

Finally shift all data slightly back in time preserving
the positive margins. Undo the shift on the approximants.
The error is multiplied in graph norm of order $k$ by
at most $\|(1+H)^k e^{-tH}\|$ for that fixed shift $t>0$.
This proves the assertion. Taking empty exterior and using
the heat core of fullcone §2 proves density of separated
classes on the entire space and in every fixed energy
graph norm. No assertion about generating all of them
by a chosen small set of charge-conjugation even fields
enters the proof.
