# Complete exceptional packings on an odd output

Fix the actual held links, tags and their set $D$ of all output
flags. Use the final exceptional family after the prescribed
mask changes. Each legal packing has disjoint supports and
covers $D$ exactly. Let $R_*$ bound the weighted hit of these
entries from (14)–(16), with remaining flag cost $\nu_*>0$
of order $S^2$, and let $W$ be the retained chord weight.
For marked inputs use the rescaled activities of integration §4
wherever that smallness choice is required. Restore the original
radii degree by degree, including the raw birth allowance. At the
chosen scale $R_*<1$ after delay. Then the absolute sum of
products, including the weights on slots and the chosen source
radii but **removing** the flag and chord weights, satisfies
$$
 \mathcal P(D)\le
  \begin{cases}
       1,&D=\varnothing,\\
       R_*\exp[-\nu_* |D|-W(D;V)],&D\ne\varnothing .
  \end{cases}                                                     \tag{17}
$$
Indeed first keep the tilts. For nonempty remaining flags take
the least one in a fixed order. Its unique covering entry has
total cost at most $R_*$. Remove its entire assignment, with
all previous exclusions still imposed. Each possible remainder
has cost at most one by induction. Empty assignment admits
only the empty completion or no completion. Every packing has
one traversal, with no count of orders. Remove the tilts by
additivity on the disjoint assigned sets. This uses the
**summed** labelled bound at each hit. A supremum for each
packing taken after adding its terms would not suffice.
In particular no factor exponential in volume is needed in
(17). An unrelated regular exponential is outside this result.

For a merged contribution with at least one failed mask use
also the counting tilt $\lambda$ of (15) before this induction
and remove it at the end. For at least $j$ occurrences the
gain is $\lambda^{-j}$. The same argument works with the
pre-reserved nonsmall-group count of (11). These are tests
of the absolute expansion.

Let $n=n_s$, $z=n^2t'$ and
$G(z)=\max(2-6z,2/3-z,0)$. Rank four gives
$$
      \sum_{q:r'_q>t'} r'_q\ \ge\ n^2 G(z).                        \tag{18}
$$
By Odd/flags (19), the total chord exceeds or equals $2n^2$.
Remove the good faces at cost at most $6n^4 t'$. Also each
basepoint has a plane with chord at least $2/3$. Remove at
most $n^2t'$ there, and sum over basepoints, choosing only
one plane each. Every face has at most $n^2$ preimages.
This proves (18), and if $z<2/3$ the same plane count
gives at least $n^2$ failed faces and $|D|\ge n^2/6$.

For the unweighted input use (2) on complete coverage, giving
$W\ge c_L \sqrt y S n^2 G(z)$. For the generated weight (7),
Hölder on at most $6n^4$ faces gives
$$
 W(D;V)\ge a\,6^{1-p} x_s(t')^{2-p}
                     n^{4-2p}G(z)^p .                             \tag{19}
$$
In particular at $n^2t'\le2/3-\epsilon$ the exponential in (17)
has at least this additional rate with $G(z)$ replaced by
$\epsilon$. At startup use the quadratic initial estimate of
[propagation](propagation.md) directly, giving
$c_L x_J G(n_J^2\tau_J)^2$ in that regime. Near small periods
(19) improves the flag-count estimate by the factor
of order $n^2(n^2t')^{-p}$ relative to $S_{x_s}^2 n^2$ when
$G$ is bounded below. At the intermediate large side used for
Odd/normalization the bound can be vacuous. The estimates
hold on a generated step satisfying the input hypotheses.
They do not require or imply that the earlier induction has
been run below its specified stopping level.

## Returning to the occupied state

All hits concern products before the final pairing. At a held
output with unit reference $\Psi_{P_*}$, insertion of projected
creations and removals into a ket has operator norm at most one
per unit slot. Its exterior weighted norm with $h_*\ge1$ pays
this cost. Thus (17) bounds the exceptional polynomial acting
on that ket, and on the original dressed ket after multiplying
by its norm. An additional regular exponential costs at most
the exponential of its full absolute coefficient sum. Keep
the extracted base, stationary scalar and graph factors, with
their actual signs. For the centered trace of Odd/cofactor
(1) one may bound a ket in norm and multiply by $\sqrt{6n^4}$.
This is a pointwise upper estimate only.

With paired bases $(u,-J_{\rm spin}\bar u)$ use
$X=P_+ J_{\rm spin} a^\dagger_{\rm op}+P_-a_{\rm op}$ and
$X_i\Omega_+=0$. The trace sums
$\sigma(fX)(\bar f J_{\rm spin}X)$ over both signs and the
first member of each unit Weyl pair. At a fixed microscopic
field and a real spin-blind centered history $R$ its value
is $c_1\|Ru\|^2$ for one zero line and zero on extra lines
by Odd/cofactor (2)–(3). At the identity history this is
$c_1$. The trace at a later step does not count the original
coefficient without the map $R$. Preserve undivided higher
sources even on strata where $c_1=0$. Equations (17)–(19)
bound neither the integrated ratio by $z_1$ nor the
propagation of a lower bound on that trace.
