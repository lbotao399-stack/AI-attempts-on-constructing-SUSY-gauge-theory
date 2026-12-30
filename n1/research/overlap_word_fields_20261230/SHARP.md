# From finite scalar sandwiches to operators

## Which data are supplied?

Fix the positive words, their Gram matrix $G$, their translations $C_t$,
and the vacuum of [the common reconstruction](../overlap_euclidean_energy_20261230/CteBuildClaim.lean).
Once a compatible cover is given, its translations give the forward
spectrum, and each positive word has a smooth lift. [Labels](SrcLabels.lean)
provides the other GoT data. The zero field in `carrier` only fixes the
types. The result uses the new field installed by `withField`.

A [probe](FdLetterData.lean) is a finite linear combination of reflected
sandwiches with the ordered insertion list between the two words. For
compact spatial tests the insertion lists eventually lie in every open
slab about time zero. The reflected and translated lists and coefficients
must agree after reindexing. [The reflection calculation](FdLetterEnd.lean)
takes care of the signs and derives the two asymptotic coefficient laws.
Asymptotic linearity is a separate [scalar test](FdContactData.lean).

## Why do the probes converge?

For label $V$, spatial test $g$ and dyadic $\lambda=2^{-n}$, first shift
both words by $3\lambda/4$. At width $s=\lambda/2$ take two pairs of
linear maps on formal finite words. For each pair the
[board test](EbPClaim.lean) asks for reflected adjointness and estimates
on the diagonal at dyadic powers of the product. Their two allowed sizes are

$$
D\,\mathrm{gridMass}_j(g)\,s^{-(k+j_0+1)}
\quad\text{and}\quad
D\,\mathrm{gridMass}_j(g)\,s^{-k}.
$$

The integers and $D$ can depend on $V$. They must work for **all** $g,n$.
An additional [error test](FdTwoClaim.lean) compares each shifted probe to
a finite sum. It has an undifferentiated first layer and a second layer
with signed binomial coefficients of order $J=j_0+3$. The positive
difference mesh tends to zero. The difference between the scalar probe
and this sum must tend to zero entry by entry.

* [Slab estimates](SlbEnd.lean) descend through the null space.
  The [trace calculation](EbTEnd.lean) identifies the finite difference
  limit using heat-damped powers of the actual time generator. This
  establishes convergence of the model sums.
* [The two-layer estimate](FdTwoEnd.lean) transfers that convergence
  and the cost bound to the shifted probes. The loss in the dyadic
  bound is $k+J$. [Retreat and the contact limit](FdContactEnd.lean)
  recover the unshifted entries. The strict positive margin is used
  separately for each word.
* [The dyadic bound](FdSlabEnd.lean) yields an estimate on arbitrary
  finite sums. In particular the estimate is compatible with null
  vectors, a conclusion that would not follow just from bounds on
  individual entries.

## Extensions and alternate entry points

[The graph extension](EbWEnd.lean) uses simultaneous approximation for
all Hamiltonian powers. [Restriction to the plane](FdTraceEnd.lean)
and [real-time smearing](FdSharpEnd.lean) then give the operator
[characterized by its matrix elements](FdPlaneClaim.lean).
[Weak powers](FdDomainClaim.lean) characterize smoothness of the
vectors produced from the forms.

* [CommonFields.ordered](SrcEnd.lean) starts later, with spacetime kernel
  entries and finite word bounds, a time-difference identity and two
  geometric tests.
* [CommonFields.from_heat](HotEnd.lean) uses heat tests instead.
* [CommonFields.probes](WrdEnd.lean) accepts general convergent slab
  approximations. [CommonFields.rates](RateEnd.lean) supplies these
  approximations from the two more specific estimates above.

These are sufficient conditions. A physical application still has to
produce the estimates, the approximation error and the geometric data.
