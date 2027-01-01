# One stored-link derivative on the doubled lattice

This packet proves a volume-independent estimate for `Paper.overlapSlope`. It also applies it to the two terms obtained by deleting the sole gluino of the target strength field, with the original vacuum normalization. The [proof](PROOF.md) fixes the sign, cut, generator and location of each link. All statements here are at finite cutoff.

## The operator estimate

Write $r=1023/1024$ and $A=557056$. Use periodic sup distance in units of the fermion lattice. Let $e=(z,\mu)$ and let $L$ be the derivative of the overlap operator in the left-turn direction $i\sigma_a$ of that stored link. For every regular link field, arbitrary cut and integer $m\ge0$, the [row theorem](TargetOverlapRow/Row.lean) gives

$$
 \|v L\|_2\le A r^m\|v\|_2
$$

whenever every site in the support of $v$ is farther than $1+2m$ from at least one endpoint of $e$. The endpoint can depend on the site. This is the norm of the full output row. There is no summation loss for the number of columns, spin components or sites. Without a separation condition the [global bound](TargetOverlapRow/Uniform.lean) is $\|L\|\le A$.

## What is integrated

Use the actual doubled Wilson law with `IsCutoff`. Write $p_j(U)$ for the [centered mass coefficients](../target_mass_coefficients_20270101) divided by the original massless vacuum, and $Q=\int p_2$. In the following estimates `OnSupport` requires index divisible by four on the nonvanishing support. This is the [support condition](../target_centered_susceptibility_20270101) on this same grid and cutoff. Under it $p_1=0$.

* For a coefficient row continuous on the regular set, of norm at most $B$ with the indicated support, [`distant`](TargetOverlapRow/Reading.lean) bounds the integral of the **absolute centered two-slot density** by $2Ar^m B\sqrt Q$.
* For the actual `.strength ρ σ t` spectator at $y$, [`pair_bound`](TargetOverlapRow/Result.lean) includes the scalar deletion with its sign. The integral of the absolute value of the combined normalized density is at most $Ar^m\sqrt{3(1+2Q)}$. The [pointwise cancellation](TargetOverlapRow/Contact.lean) and [raw Gram identity](TargetOverlapRow/Gram.lean) hold with `IsCutoff` alone, including at singular overlap matrices.
* For $d(y,x)>1+2m$, [`site_bound`](TargetOverlapRow/Symmetric.lean) adds the incoming link at $x-\hat\mu$ with its field-dependent inverse adjoint color inside the integral. This costs a factor $1+\sqrt3$. With generator $-i\sigma_a/2$, $g^2=4/\beta$ and $\beta>0$, the combined deletion with the prefactor of the force equation has the additional factor $1/\beta$.

[One positive mass](TargetOverlapRow/Result.lean) at the same bare coupling bounds $Q$. Alternatively [`on_list`](TargetOverlapRow/Array.lean) reads the four ordered integrated bilinear pairs and a recovering row of the mixing matrix on the same `OneArray`. It uses neither cutoff convergence nor a second choice of history.

## Scope and verification

The native field here uses the plaquette at `fineSite y` and the two-link product `fermionLinks`. There is no identification of that field with a refitted or symmetrized clover on another lattice. The two-link formula specifies the deletion part of the symmetric site force. Integration by parts for the centered force itself, multiple spectator slots, the selected index guard and uniform bounds on the physical mass response require separate arguments. No global Ward estimate or construction conclusion is claimed.

[Build and kernel replay](RECEIPT.md) · [Joint entry](CheckOverlapRow.lean) · [Public declaration list](declarations.tsv) · [Source pins](upstream.tsv)
