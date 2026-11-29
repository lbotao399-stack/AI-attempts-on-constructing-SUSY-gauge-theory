# Physical weights of the measured cold and hot translation orbits

Issue 149, Wilson–Majorana B08.3. Input `917e424260bb9b09206c006ba2b4e177bff8ccae`. The labels cold and hot refer to the two initial conditions of the gauge generator. On the two complete spacetime orbits take equal bare probabilities before including the *original* Wilson and Majorana weights. Sum over all fundamental lifts and normalize separately at each bare mass $|m|\le1/2592$. Put $V=N^4$ and $\beta=4\log N$. The following numbers are strict lower bounds on the physical log cold-to-hot odds divided by $V$.

| Period | Eight sweeps | Sixteen sweeps | Forty-eight sweeps |
|---:|---:|---:|---:|
| 36 | $123/100$ | $1/4$ | $7/500$ |
| 39 | $111/100$ | $1/4$ | $1/100$ |
| 42 | | $27/100$ | |
| 48 | | $3/10$ | |

Each of the sixteen fields has a matching SHA-256 in three independent exports, for its plaquette energy, its closed-surface prices and its spatial Wilson gap. Every measured gap minus $1/2592$ exceeds $1/1024$. The [determinant proof](../reviews/physical_orbit_odds.md) uses the trace of the original Wilson heat kernel. Its retained fourth hopping trace is exactly $-4$ times the sum of the adjoint plaquette traces. On the mass cap the degree-four heat approximation to each log Pfaffian has an absolute error at most $52V/1000$ after inclusion of the stated field-independent term. If $c$ bounds the mean fundamental half-trace on every closed hot defect surface from below, summing all subsets of the $6V$ plaquettes bounds the logarithmic center cost by $6VN^{-8c}$. The cold energy advantage minus both errors gives the table.

The same proof applies to a genuine Haar restriction with gauge invariance, all spacetime translations and all center signs. Use open balls of chord radius $2^{-76}$ on the links left after fixing a spanning tree, then take their gauge and translation orbits. If $b$ denotes the corresponding table entry, the hot integral divided by the cold integral is less than $\exp(251-bV)$. The extra constant accounts for the relative Haar volumes. On the hot component, $q$ nontree temporal adjoint bonds may each range over the entire group. The upper bound becomes $\exp(251+390q-bV)$. At $N=36$ after eight sweeps one can take $q=2600$. These odds concern the specified two neighborhoods under the physical law.

### Ward rows and the October output

On the eight-sweep period-36 cold neighborhood, the proof of the [complete-orbit theorem](complete_orbit.md) gives the intervals for the six averaged rows. Each individual point-source projection is bounded on both neighborhoods by $576\cdot2048N^{3/2}$. Adding the hot region to a cold conditional mean changes it by at most twice this number times $\exp(251+390q-bV)$, also when the two regions overlap. For $q\le bV/780$ this costs less than $2^{-100}$ at all the table entries. The optional class-bit observation in the complete-orbit proof changes each point-source mean by less than $2^{-50}$ with the bound $2048$ on the inverse. The cold tube error is below $2^{34}2^{-76}+2^{-53}$, leaving room inside $2^{-40}$ for the hot contribution. With two independent draws the [complete-cap replay](replay_complete_curve.py) therefore gives the following bounds, where $Z_N$ is the one-history normalizer of the restricted physical measure,

$$
-916\cdot10^{-18}<P/Z_N^2<-890\cdot10^{-18},\qquad
\frac{17}{50}<\frac{P}{\widehat\delta}<\frac9{25}.
$$

For exact values of $K$ distinct terminal links, write $z$ for the stiffness in the final October noise density. Conditional on any input and shared tag, the product density for these observations lies between $e^{-Kz}/Z(z)^K$ and $e^{Kz}/Z(z)^K$, where $Z(z)$ is the one-link normalizer. The bounds pass through every earlier normalized gauge step. The posterior odds bound for the open events is consequently $\exp(251+390q+2Kz-bV)$. This controls the relative weights after the observation. A general exact output can also change the six cold conditional rows, so their mass-cap bounds above are stated for the class-bit observations with controlled pointwise likelihood. [October noise and observation proof](../reviews/october_class_bits.md)

```sh
python3 -B ../reviews/replay_physical_odds.py --receipts plaquette_energies.json surface_prices.json --gap-archive hopping_fields.xz
python3 -B replay_complete_curve.py complete_cold36.xz center_field36.txt
```

The unrestricted gauge integral also includes configurations outside both neighborhoods. The upper-side Ward sign on that complement remains open.

## The complete cold orbit at period 42

At $N=42$, seed 19290420 after sixteen sweeps, the [full set of 42 mass-polynomial records](cold42_sixteen.xz) has untranslated SHA-256 `e23f4da759695c0a83ebd165d59adaeac4bc3b5695288821c22244097b6d8f73` for its gauge field. It agrees with the independent surface-price export. Use the complete spacetime translation orbit, every conditional center lift, and independent histories. The normalized numerator is strictly increasing on $-1\le2592m\le1$. Throughout this cap,
$$
 -348\,10^{-17}<P/Z_N^2<-315\,10^{-17},\qquad
 28\,10^{-15}<\widehat\delta/Z_N^2<30\,10^{-15},\qquad
 -121/1000<P/\widehat\delta<-111/1000 .
$$
Every temporal translate has the same Pfaffian and center partition. For each orbit row, first average the degree-six coefficients and their error bounds over all translates. The certified gap minus $1/2592$ exceeds $1/1024$. The 32nd surface-price bound exceeds $3/4$, so at $\beta=4\log42$ the factor per face is at most $42^{-6}$. With $q=80/42^6$, the [connected surface count](../reviews/center_surface_price.md) bounds the nonflat lift probability by $x/(1-x)<10^{-40}$ for $x=(6\cdot42^4/80)q^6/(1-q)$. Changing the two endpoint clovers on these lifts costs at most $2\cdot576\cdot1024$ times this probability per spin readout. A derivative in $2592m$ costs at most the additional factor $1024/2592$. The [rational replay](replay_cold42.py) propagates these errors before forming both ordered products on all 64 closed mass cells. The sign pertains to this measured translation orbit.

### Positive Haar event at period 42

The same period-42 inequalities, including the strict positive derivative of $P/Z_N^2$ in $x=2592m$, hold when both independent histories are conditioned on the union of the cold and hot open tubes. Use the full gauge and translation saturation, radius $r=2^{-76}$ on the nontree links, every fundamental center lift, and let any 1000 specified nontree temporal links of the hot component range freely. The physical Wilson and oriented Majorana weights set the relative probabilities at each mass. One may also prescribe an edge-disjoint October class-bit word in each history at the frequency of the [class-bit theorem](../reviews/october_class_bits.md). With different words the normalizer is the product of their one-history normalizers.

In a matching gauge the Wilson matrix on the cold tube changes by at most $8r$ in operator norm. Its inverse at the representative and on the tube have norms below 1024 and 2048, respectively. Each closed surface's mean fundamental half-trace changes by at most $4r$. The archived lower bound exceeds $3/4+4r$, so the preceding center-probability bound applies throughout the tube. Let $p$ denote that bound. By the four-clover comparison, each spatially averaged row and its $x$ derivative change by less than $2^{34}r+2\cdot576\cdot2048p$. The [$x$-derivative calculation](../reviews/measured_tube.md) uses the squared inverse divided by 2592 and the same flat center lifts. The score $\operatorname{Tr}(D_W^{-1})/(2\cdot2592)$ differs from its representative by at most $6\cdot42^4\cdot8\cdot2048\cdot1024\,r/2592<2^{37}r$. It is constant across translations of the representative. Translation averaging gives a uniform comparison with the complete reference orbit even where translated tubes overlap. The derivative of the signed normalized mean includes a covariance. Subtracting the reference score and the reference translation-averaged row bounds this covariance by twice the row error times $2^{37}r$.

The [physical odds calculation](../reviews/physical_orbit_odds.md) bounds the probability of the extra hot region by $\exp(251+390000-27\cdot42^4/100)<\exp(-400000)$. Its spatial gap gives the same inverse upper bound 2048 with the specified temporal bonds free. The absolute point-source row and its $x$ derivative are at most $576\cdot2048\cdot42^2$, and the absolute score is at most $6\cdot42^4\cdot2048/2592$. The October word likelihood divided by its reference is within $2^{-53}42^{-316}$ of one. For either change of probability law, if the variation norm of the difference is at most $\eta$, the derivative of a normalized row changes by at most $\eta(\|\partial_x X\|_\infty+3\|X\|_\infty\|S\|_\infty)$, where $S$ is the score and $X$ the point-source readout. This follows by subtracting the expectation of the derivative and the two terms of the covariance. On each change the variation is at most $4\cdot 2^{-200}$. The [rational replay](replay_cold42.py) verifies that the combined value and derivative errors fit inside $2^{-40}$ and that the same bounds survive on all 64 cells. The measure of the complement in the unrestricted signed Ward products is still undetermined.
