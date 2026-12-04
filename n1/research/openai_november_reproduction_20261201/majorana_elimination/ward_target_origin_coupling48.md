# Independent histories in the period-48 Ward sign test

At $N=48$, $\beta=4\log48$, $m=-1/2592$, take the three target-coupling descendants of parents $0,1,3$. For each use the measured Ward rows at origins $0,24$. Here $P$ is the centered numerator and $\widehat\delta$ its fitting denominator at time 16, in the [matched-mass normalization](ward_target_matched_mass48.md). The following finite enclosures include both interval-solver and center-lift error.

With independently uniform origins and any nonnegative exchangeable law for the two parent labels,
$$
 10^{18}\left(P-\frac{29}{84}\widehat\delta\right)>50153 .
$$
Indeed evaluate the contrast on the six symmetrized parent pairs in order $00,01,03,11,13,33$. The lower interval endpoints, rounded down in the same units, are $50153,344586,233142,276175,440799,50323$; the first unrounded endpoint exceeds $50153$. A nonnegative pair law takes a convex combination of these six numbers.

Now draw the two parent labels independently with any common probabilities. Couple their two uniform origins by any joint law independent of the parent labels. Over this class the exact finite-data readings obey
$$
 11937 < \inf 10^{18}\max(P,-\widehat\delta) < 12019 .
$$
Every permitted origin coupling is a convex combination of the equally likely same-origin pairs and the equally likely opposite-origin pairs. On a triangle in the simplex of parent probabilities, polarize each quadratic using each unordered pair of its vertices. The six resulting values at either origin coupling generate the whole triangle by nonnegative barycentric products. On each of 28 covering triangles the replay finds an interval of $u\in[0,1]$ for which every control at both couplings satisfies $10^{18}[uP-(1-u)\widehat\delta]>11937$. For the upper bound choose always-opposite origins and parent probabilities $(2140,0,1731)/3871$. The scaled enclosures are $[11956,12019]$ and $[-12019,-11894]$ respectively, with the strict upper bound from the unrounded endpoints.

Dependence within both pairs can give the opposite conclusion on these same fields. Draw the parent pair $00$ with probability $13/18$ and $33$ with probability $5/18$. Independently of this choice use the same uniform origin in both histories. The result is
$$
 10^{18}P\in[-4895,-4830],\qquad
 10^{18}\widehat\delta\in[19194,19301].
$$
Thus a negative fitted numerator with a positive denominator can come from the history pairing alone. The unrestricted signed integral still requires its own sign estimate.

## Both masses on the same parent and origin law

The [third positive-mass receipt](ward_target_third_positive48.json.xz) closes the three-parent comparison at $+1/2592$. Slurm job 6149071 used the same parent-3 links, seed and four trajectories as its negative-mass partner. Every proposal was accepted on all six descendants. Use the same law at both masses: choose parent $0$ with probability $51/70$ and parent $3$ otherwise, and use that parent in both histories. Use the same uniformly chosen origin in both histories, independently of the parent choice. With independent sampling in the last two columns, each history instead draws a field uniformly from all three parents and an origin uniformly from the two measured origins.

| Bare mass | Coupled $10^{18}P$ | Coupled $10^{18}\widehat\delta$ | Independent $10^{18}P$ | Independent $10^{18}\widehat\delta$ |
|---|---:|---:|---:|---:|
| $-1/2592$ | $[-156,-90]$ | $[34164,34270]$ | $[-26222,-26163]$ | $[-852900,-852777]$ |
| $+1/2592$ | $[147,209]$ | $[34979,35080]$ | $[-25857,-25802]$ | $[-834598,-834482]$ |

The correlated numerators keep these opposite signs and both denominators stay positive for every parent-0 probability in $[72837/100000,72869/100000]$. The enclosures verify both ends of that interval and each raw reading is affine in this probability. Taking the observed sign change as a mass bracket would therefore mistake a correlated two-history statistic for the physical determinant.

Li Botao, human operator. OpenAI Codex, calculation. Distinct internal OpenAI Codex reviewer `scope_review` independently bounded the simplex minimum by eliminating the origin parameter and subdividing the field weights with Taylor bounds, verified the third Slurm receipt and reproduced the two-mass dependency test. [Exact interval replay](check_ward_target_origin_coupling48.py)
