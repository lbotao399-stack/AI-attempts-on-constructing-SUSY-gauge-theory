# Moments of the four-origin physical Ward insertions

Fix the thermal $6^4$ Wilson lattice, any finite Wilson stiffness $\beta\ge0$, and either base mass $m=-3/4,-7/8$. Write $P_m$ for its charge-normalized bare Pfaffian. Let $O_m$ be any one of the 18 entries returned by the original [four-origin measurement](../../ward_sample.py). The three source clovers are electric, magnetic and full. The three sinks are $\chi$ on slice two and the centered time differences of $T_0,S_0$ on slices three and one. The spin traces use the identity and $\gamma_0$. The spatial origins are $0,21,111,126$ with their original weight $1/4$.

Under Wilson probability reweighted by $|P_m|$, every $O_m$ and every signed base insertion $\operatorname{sgn}(P_m)O_m$ has finite first absolute moment and infinite second moment. For each physical endpoint $m'=m\pm1/5184$, the same conclusions hold separately for both recorded reweighting quantities
$$
\frac{P_{m'}}{|P_m|},\qquad \frac{P_{m'}O_{m'}}{|P_m|}.
$$
The base sign itself has squared magnitude one almost surely. All these statements hold for the incoming marks after conditioning on a final gauge field of a finite compatible October history at finite stiffness. [Two-sided conditional density bound](../README.md#the-recovered-october-conditional-law)

**Polynomial calculation.** Vary the fundamental Cartan link at site zero in one of the four directions, with eigenphases $y,y^{-1}$. The two nonconstant adjoint phases are $y^2,y^{-2}$. Each has rank at most four in the Wilson matrix, two spin components for each orientation. Deleting matched rows and columns from the skew matrix preserves the rank bounds. Determinant multilinearity and the Pfaffian square identity then bound the Laurent exponents of every relevant Pfaffian by $[-4,4]$. Each fundamental clover encounters the varied link at most once in each leaf. Hence, at any mass under consideration,
$$
p(y)=y^4P_m(y),\qquad q(y)=y^6P_m(y)O_m(y),\qquad
\deg p\le8,\quad \deg q\le12 .
$$
The factor $P_mD_W^{-1}$ extends across singular configurations by the two-row Pfaffian cofactors and the fixed charge matrix. This also proves continuity on the compact real field space.

On the [rational link fixtures](check_resultants.py), the solver forms the free antiperiodic Wilson Green function by a finite Fourier transform. The finite-rank update gives the ratio of the interacting and free determinants. At the first good phase in each circle the full-lattice residual vanishes on all 48 computed Wilson columns. From 32 good phases, interpolate $y^8\det D_W/\det D_{W,\mathrm{free}}$ as one polynomial of degree at most 16. Its square-free decomposition has only even multiplicities. Taking half of every multiplicity produces one coherent monic square root on the whole circle, up to the irrelevant constant factor. Dividing the interpolated $y^{10}O_m\det D_W/\det D_{W,\mathrm{free}}$ by that root gives $q$ up to a nonzero scalar.

| Numerator paired with the base $p$ | Masses | Directions | Nonzero resultants |
|---|---:|---:|---:|
| Base marked Pfaffians | 2 | 4 | $2\cdot4\cdot18=144$ |
| Endpoint marked Pfaffians | 4 | 4 | $4\cdot4\cdot18=288$ |
| Endpoint Pfaffians | 4 | 4 | $4\cdot4=16$ |

At both centers all 144 base tests passed independently modulo 12289 and 7681. The second calculation uses consecutive phases $2,\dots,25$, fundamental matrix clovers, direct spin traces, and rational interpolation of the observables. For the endpoints all 304 tests passed, and a second calculation recovered the denominators from the direct physical scalar fits and checked all 304 gcds modulo 18433. The paired endpoint receipts use 7681 for $(-3/4,1)$ and $(-7/8,2)$ and 12289 elsewhere. In each of those two circles one resultant vanished modulo 12289. Changing the prime preserved the rational link fixtures. The base $p$ always has degree eight and nonzero constant. Its nonzero resultant with any listed numerator modulo one prime implies nonvanishing in characteristic zero, including under fixed-degree padding since the base has full degree. [Center receipts](resultants.json) · [Independent center receipts](ward_residues_prime7681.jsonl) · [Endpoint receipts](endpoints.jsonl)

**Real zero and integration.** At each mass the [certified fields](../README.md) supply open sets of opposite base sign. The [one-link path argument](../point_source_second_moment.md) gives some link circle containing both signs. Translate that link to site zero, retaining the unitary spinor sign across the time seam. Gauge rotations at its distinct endpoints take its initial value to identity and rotate its generator to the chosen Cartan axis. The opposite signs persist on an open set of backgrounds of the other links. The four physical sources stay fixed in the resultant test.

For each direction the product of the required resultants and the extreme base coefficients is real analytic on the connected product of the remaining link groups, possibly complex valued. Each factor has a witness there. Their simultaneous nonvanishing set is dense and open. It meets the open set with opposite signs in the direction selected by the path. In the adjoint phase $y^2$ the base, after clearing the negative powers, has degree at most four. Two distinct sign-changing roots have odd multiplicity, so at least one is simple. Every numerator in the table survives there. At a simple zero $P_m$ itself is a smooth transverse coordinate. For a surviving numerator the second-moment integral in a small box dominates a positive constant times
$$
\int_0^h\frac{dt}{t}=\infty,\qquad h>0.
$$
The first absolute moment reduces to an integral of the absolute continuous numerator against a bounded Wilson density. In both certified mass windows of half-width $2^{-16}$ the same conclusions hold away from a finite exceptional set of base masses. Indeed, fixing each rational link witness and substituting $m'=m\pm1/5184$ leaves a polynomial in $m$ in every padded resultant and extreme base coefficient. The center tests certify that these polynomials are nonzero.

The cluster's separate binary64 phase scan at $m=-3/4$ located the active link with flattened index 4257. The two held-out Pfaffian residuals were below $10^{-11}$ and both maximum cofactor residuals were below $1.5\cdot10^{-10}$ in the recorded scaling. It located four candidate roots on the fundamental circle. [Numerical scan](ward_circle.py) · [Raw CRC records](circle.rows)

From this directory, with NumPy, SciPy and SymPy, run

~~~sh
python3 -B check_resultants.py
python3 -B check_ward_residues_independent.py
python3 -B check_endpoints.py
python3 -B check_ward_mixed_independent.py
~~~

The four replays recompute the quantities and compare them with the archived receipts. Operator and AI attribution follow issue #85. A separate Codex reviewer reconstructed the center calculation using the second prime and checked the passage to real Haar integration. [AI scope review](ward_resultant_scope_review.md)

[Independent mixed-mass receipt](ward_mixed_independent.jsonl) · [Endpoint and sampler scope review](endpoint_bounded_ward_scope_review.md)

All these elementary marks have finite absolute moments of order $p<5/4$ for $p>0$. The exterior-independent patch theorem and its one-link Haar-refresh minorization control the positive three-mass envelope. The local fermion force has an optimal weak second-moment tail and uniformly bounded subquadratic moments along the proved logarithmic-running interval. [Patch proof](patch_moments.md) · [Force proof and applicable mass interval](local_fermion_force.md)
