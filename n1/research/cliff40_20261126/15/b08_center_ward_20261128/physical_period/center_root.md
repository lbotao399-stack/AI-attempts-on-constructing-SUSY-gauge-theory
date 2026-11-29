# The Ward zero on four measured time translates

Issue 149, Wilson–Majorana B08.3. Li Botao, human operator. OpenAI Codex, calculation. Input `3bfc3aacfc46a4f9bcaa6fed4633216c4d46c811`. On the $36^4$ lattice at $\beta=4\log36$, take the cold start with seed 16000320 after eight sweeps. In each of two independent histories take time shifts $1,3,20,22$ with equal weight, average all spatial origins, and integrate every fundamental link sign with its conditional Wilson weight. The oriented adjoint Pfaffian is positive and identical across the four translates for each bare mass $m$. The source-to-sink separation is twelve lattice steps with the original antiperiodic temporal seam.

Write $x=2592m$ for the mass argument of the stored polynomials. For the resulting six averaged Ward projections $c_i,\tau_i,s_i$ ($i=1,2$ are the two spin readouts), the ordered products are $P/Z_N^2=s_2\tau_1-s_1\tau_2$ and $\delta=\widehat\delta/Z_N^2=c_1\tau_2-c_2\tau_1$ in the [original convention](../../b08_actual_tuning_20261128/tuning/sources/full_ward_numerator_calibration.md). Here $Z_N$ is the positive one-history partition function on the specified support. They satisfy on $[-1,1]$

$$
\delta>79/10^{14},\qquad
5/10^{16}<\partial_x(P/Z_N^2)<56/10^{17},\qquad
23/50<2592m_{\rm root}<33/50 .
$$

### Inverse and mass derivative

For each spatially averaged spin source $b$, let $v_j$ be the dyadic iterate from the cluster solve at degree $j$, and let $D_0$ denote the normalized-link Wilson matrix at zero mass. The polynomial iterate is $v(x)=\sum_{\substack{0\le j\le6\\\mathrm{polynomial\ degrees}}}x^jv_j$. Its residual under $D_m=D_0+xI/2592$ has coefficients

$$
r_0=b-D_0v_0,\qquad
r_j=-v_{j-1}/2592-D_0v_j\quad(1\le j\le6),\qquad r_7=-v_6/2592 .
$$

The archive stores outward bounds for the norms of these coefficients and intervals for the sink contractions of each iterate. At every $|x|\le1$ let $R$ be the sum of the eight norm bounds and $R'$ their sum weighted by their degrees. The certified spatial gap $g$ gives $h=g-1/2592>1/800$ on the full mass interval. Applying the inverse to the residual, then differentiating the identity, yields

$$
\|D_m^{-1}b-v(x)\|\le R/h,\qquad
\|\partial_x(D_m^{-1}b-v(x))\|\le R'/h+R/(2592h^2).
$$

Multiply each error by the appropriate certified sink norm before summing the four spin columns with the two prescribed spin signs. Horner interval evaluation gives the value and derivative enclosures. The [exact rational fixture](certify_check.py) checks twelve individual sink norms, 48 complex contraction magnitudes, four squared residuals and six Ward projections.

### Center integration

Undoing the time shift in each exported link array gives the same SHA-256, `3b442a6acc75fe6fa95a206c67e683ca883ae673372d924cff67467979a6ee98`. The [surface record](center_field36.txt) hashes a separately exported array. For every three-cube the two lowest interval half-trace bounds have mean above $131/250$. Each cube sees an even number of defect faces and each face belongs to four cubes. Pairing in each cube bounds the sum of half-traces on any closed defect set below by $131/250$ times its area. The conditional probability of a nonempty defect set is therefore below $5/10^{23}$ by the [surface count](../reviews/center_surface_price.md).

A spatially averaged spin source has norm at most $12N^{-3/2}$, and a spatially summed sink norm at most $12N^{3/2}$. A flat lift preserves the clovers; all lifts have the same adjoint inverse. Writing $p$ for the defect probability, integration changes each spin projection by at most $2(576/h)p$ and its $x$ derivative by at most $2(576/(2592h^2))p$. Translation preserves the conditional center partition function and the Pfaffian, so the normalized four weights are exactly equal throughout the cap. The degree-six records bound the normalized numerator below $-77/10^{17}$ at $x=-1$ and above $18/10^{17}$ at $x=1$. Each of 32 closed mass cells satisfies the displayed slope and denominator bounds. The rational interior points $23/50,33/50$ give opposite signs.

```sh
python3 -B replay_center_root.py four_origins.xz center_field36.txt
```

The [positive-volume extension](../reviews/measured_tube.md) integrates the physical law on the union of four disjoint adjoint neighborhoods of chord radius $2^{-76}$ with all center lifts. Spatial translation invariance of each neighborhood recovers the original point-source expectation. Their equal mass-dependent normalizers preserve the four weights. Adding $2^{-40}$ to each row and scaled derivative error in the replay retains the denominator, slope and interior sign bounds.

The [complete translation orbit](complete_orbit.md) of the same field has a strictly negative numerator throughout the cap. The unrestricted adjoint gauge integral remains open.
