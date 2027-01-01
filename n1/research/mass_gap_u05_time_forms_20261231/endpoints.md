# Boundedness for every forward time translate

Fix a positive word $F$. Its supports are compact and strictly
time-ordered above the plane. We need a bound on
$|S(\Theta F\, T_t F)|$ independent of $t\ge 0$.
Write $d>0$ for the fixed grid spacing and $H$ for the half-period.

## Finite chain

Choose $M>0$ containing the supports in the coordinate box of
radius $M$. Fix an integer $q$ with $qd\ge M+d+1$. Write
$t=r+kd$, $0\le r\le d$. For large periods the grid gives
$H=(J+q)d$ with $J\ge k$. Set $s_j=r+jd$ for $0\le j\le J$.

[The collar estimate](Collar.lean) gives a positive common
distance from the seam, the plane and the other supports within
each translated word. At fixed period and cutoff define

$$
 a_j=\operatorname{Re}\langle \Theta(T_{s_j}F)\,T_{s_j}F\rangle .
$$

For $0<j<J$ the two words at $s_{j-1}$ and $s_{j+1}$ give
a two by two form. Translating both blocks by $d$ or $-d$
[identifies the off-diagonal entries](Cross.lean) with the
middle diagonal entry. Testing the approximate form with
$(1,-1)$ yields [the chord inequality](Chord.lean)

$$
 2a_j\le a_{j-1}+a_{j+1}+\eta.
$$

For any fixed $\eta>0$ all these inequalities hold on one
cutoff tail by finiteness of the chain. The
[maximum principle](Maximum.lean) applied to $a_j+\eta j^2$
then gives

$$
 a_k\le\max(a_0,a_J)+\eta J^2 .
$$

We choose $\eta=\varepsilon/(J^2+1)$ **after** fixing the
period and **before** removing the cutoff. The hypotheses do
not give a rate uniform in $J$. Dropping the factor $J^2$ from
this argument would be unjustified.

## Two fixed endpoints

The [seam identity](seam.md) gives the last entry with reversed
blocks at displacement $H-s_J=qd-r$. The reversed word is
strictly ordered since $qd-r>M$. The three words at $k$, at
zero and at the reversed endpoint are independent of the
period. [Take the inner limit first](Under.lean), let
$\varepsilon$ decrease to zero and then use convergence of
the three fixed words along the period sequence. This gives
[`Reads.endpoint`](Bound.lean).

For the first endpoint $r$ varies in $[0,d]$, and for the second
$qd-r$ varies in $[qd-d,qd]$. The tuples swept out by the
supports form a [compact set of distinct tuples](Sweep.lean).
The [full integrand](SweepIntegral.lean) is continuous on the
product of the compact parameter interval and that set, and
vanishes off the set for each parameter. Its common supremum
bound times the volume gives the [integral bound](BoundedFamily.lean).
Thus [one bound](Uniform.lean)
works for all diagonal values, including arbitrarily large $k$.
Finally, the two by two positive matrix for $F,T_t F$ and
[the mixed-entry estimate](Pair.lean) give
[`Reads.bounded`](LongTime.lean). The bound can depend on $F$
and the continuum representative.
