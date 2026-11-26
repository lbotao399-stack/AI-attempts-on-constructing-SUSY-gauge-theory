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

### Full temporal-link sign at the two certified masses

Let $D$ be the thermal Wilson operator at the archived mass and field. At site zero and its forward temporal neighbor 216, let $O$ inject the output spin spaces $(-,+)$ and $J$ the input spaces $(+,-)$, in the original temporal gamma-matrix basis. The change at any single temporal link quaternion has the form $O T J^*$ with $\|T\|\le2$ and $\operatorname{rank}T\le8$. The dyadic witness $Y$ has twelve columns, one per output source.

| Mass | Upper bound on $\|DY-O\|_F$ | Upper bound on $\|J^*D^{-1}O\|$ |
|---:|---:|---:|
| $-3/4$ | $3543/2^{42}$ | $1/8$ |
| $-7/8$ | $55/2^{36}$ | $5/32$ |

Each integer check floors the onsite and eight rational hopping contributions in units of $2^{-42}$. Adding nine units to the lower residual encloses each exact real or imaginary component from above. The checker sums squared integer envelopes and uses the archived shifted Schur gap to bound the error in $Y$. Run `python3 -B certify_full_link.py` in this directory. [Exact residual checker](certify_full_link.py) · [Two receipts](full-link-results.json) · [First witness](link-columns-810019.i64.gz) · [Second witness](link-columns-810011.i64.gz)

At both masses, all other links may move by quaternion chord $2^{-20}$ and the mass by $2^{-16}$. For every marked quaternion the full Wilson singular gap then exceeds $2^{-18}$ and the conditional probability of negative sign under the absolute law is exactly one. At a flat exterior on any even thermal torus with each periodic spatial extent at least three, replacing one temporal quaternion gives a bare Pfaffian at least $2^{-16}$ times its positive free value at every real mass. On the $6^4$ torus the ratio exceeds $(2/5)^4$, and the sign stays positive when all other links have chord at most $1/256$ from identity. Conditioning further on the outgoing field of a finite compatible October gauge history preserves the deterministic sign on each such fiber, since its kernel is strictly positive there. [Proof and independent integer-grid review](full_link_scope_review.md) · [Six-site rational Fourier check](check_flat_temporal_link.py) · [Interval receipt](flat-temporal-link.json)

### Signed integrals on the marked subgroup circle

At site 1064 in direction one, keep the exact archived rational prefix field and the axis of the first varying link. Here both orientations occur on the same circle. Write $E$ for the injection of its two complete endpoint sites, $D$ for the baseline Wilson operator, $C$ for charge conjugation, and $\Delta$ for the 24-dimensional hopping change. The point-source inverse updates by
$$
D^{-1}-D^{-1}E(I+\Delta E^*D^{-1}E)^{-1}\Delta E^*D^{-1}.
$$
In the quotient of skew Pfaffians the rank update has the $48$-dimensional matrix
$$
\begin{pmatrix}E^*(CD)^{-1}E&I_{24}\\-I_{24}&C\Delta\end{pmatrix}.
$$
Its Pfaffian equals one at zero update. Skew block elimination, first for invertible skew diagonal blocks and then by polynomial continuation, gives its Pfaffian as the signed ratio. The direct four-origin Wilson residual was below $2\cdot10^{-11}$ and all 18 phases matched the original cluster orientations. [Rank update](one_link_ward.py) · [Independent full-matrix phase records](circle.rows) · [Replay](check_circle_update.py) · [Numerical residuals](fast-circle.json)

The Wilson weight is proportional to $\exp(T\cos(\theta-\phi))$ for the measured staple strength $T$ and angle $\phi$. At each of the three masses the signed Pfaffian has even frequencies through four. Each marked Pfaffian has frequencies through six. Sixteen equispaced phases fix the Fourier coefficients and two additional phases check them. The harmonic $e^{ij\theta}$ integrates against the normalized staple to $e^{ij\phi}I_{|j|}(T)/I_0(T)$, where $I_j$ is the modified Bessel function. For the absolute denominator the numerical integration splits at the four reconstructed sign changes at each mass. The archived binary64 negative conditional probabilities on this single circle lie in $(0.99999975,0.99999976)$, $(0.99999832,0.99999833)$ and $(0.99999085,0.99999086)$ in increasing mass order. [Three-mass integration](integrate_circle_masses.py) · [All 54 physical marks](fiber-masses.json) · [Finite rotations and sign changes](finite_rotation_force_review.md)

### Integrating one complete physical link

The shifted Schur comparisons at $\pm1/32$ gave the same negative inertias, 3890 and 3886, at masses $-3/4$ and $-7/8$. The central Schur gaps exceed $31/1000$. In each field every mass within $1/512$ of the center and every exterior within quaternion chord $1/8192$ retains the negative sign over the entire marked temporal link. Its full Dirac singular gap exceeds $1/2048$. In particular this holds at both measured endpoints $m\pm1/5184$. [Four shifted factorizations](wider-inertia.jsonl) · [Replay the factorizations](widen_full_link.py) · [Exact bounds](temporal-margins.json)

At each central mass there is also a mixed-sign temporal fiber. Retain all archived spatial links, keep the first indicated number of temporal links in flattened site order, and set the other temporal links to identity.

| Central mass | Two prefix lengths | Certified negative inertias | Pfaffian signs |
|---:|---:|---:|---:|
| $-3/4$ | 830, 831 | 3888, 3890 | $+1,-1$ |
| $-7/8$ | 576, 577 | 3888, 3886 | $+1,-1$ |

The signs persist for quaternion chord $2^{-23}$ about each endpoint and mass displacement $2^{-19}$. Translation carries each marked link to site zero with the same thermal spin structure. [Eight comparison factorizations](mixed-temporal.jsonl) · [Prefix generator](certify_mixed_temporal.py) · [Independent scalar replay](check_temporal_margins.py)

Write $\nu$ for the unnormalized signed bare Wilson–Majorana measure, and $\pi$ for forgetting one temporal link. For every finite $\beta\ge0$ throughout those two smaller mass intervals,
$$
 |\nu(1)| < \|\pi_*\nu\|_{\rm TV} < \|\nu\|_{\rm TV}.
$$
The first strict inequality uses the open positive and negative whole-link fibers. On the mixed exterior, integrating over either endpoint ball gives positive mass of the corresponding sign. The loss of total variation is twice the integral of the smaller of these two signed-part masses over the exterior. Taking the two explicit tube radii gives a strictly positive lower bound. The pointwise positivity of finite October gauge histories gives the same strict inequalities for the incoming measure reweighted by the likelihood of any fixed compatible output. [Proof and separate AI review](marginal_scope_review.md)

The signed vacuum and each marked Pfaffian restrict to spherical polynomials on the marked unit quaternion of degrees at most four and six respectively. Relative to the staple axis, a 26-point spherical rule integrates the transverse two-sphere. At seven radial nodes the degree-six polynomial is expanded in the $SU(2)$ characters. Its character of degree $j$ integrates against normalized Wilson link noise of strength $T$ to $(j+1)I_{j+1}(T)/I_1(T)$. At $T=0$ only the constant survives. Seven radial nodes and a second, rotated eight-node calculation agreed on all 19 integrals to absolute difference below $3\cdot10^{-13}$ at each of the six field–mass pairs. The numerical comparison divides by the archived absolute Pfaffian at the corresponding mass. The source inverses had direct residual below $2\cdot10^{-14}$. [Full physical-link integration](integrate_su2_link.py) · [Six sets of signed marks](three-mass-haar.json)
