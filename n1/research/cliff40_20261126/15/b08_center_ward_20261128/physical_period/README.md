# Full-period Wilson–Majorana measurements

Issue 149, B08.3, PR 207. Li Botao, human operator. OpenAI Codex, calculations and implementation, with separately attributed internal AI reviews. Input `f9217440b372fd8491032c0b62f4203ef662f6ef`. The original numerator and denominator involve two independent spatial-source averages. The prescribed separation is $N/3$, with centered differences at $N/3\pm1$, an antiperiodic temporal gluino and $\beta=4\log N$.

## Both endpoint masses on the first two periods

The [eight cluster records](validation.rows.gz) cover the four spatial fields below at both $m=\pm1/2592$. They include all four source residual enclosures, six outward-rounded real trace enclosures, and all twelve one-link response solves. Each field was generated with eight pure Wilson heat-bath sweeps on 32 threads. The fields are diagnostics of the two initializations.

| Period | Separation | Start | Seed | Strict lower bound for $\operatorname{Re}D_0$ |
|---:|---:|---|---:|---:|
| 36 | 12 | Cold | 16000320 | $19/10000$ |
| 36 | 12 | Hot | 16000321 | $22/10000$ |
| 39 | 13 | Cold | 16000322 | $17/10000$ |
| 39 | 13 | Hot | 16000323 | $25/10000$ |

The exact dyadic lower endpoints are stored as `spatial_gap` in each record. Each exceeds $1/600$. Thus on these four spatial fields and for every choice of temporal links, $\operatorname{Re}D_m>(1/600-1/2592)I$ on the entire mass cap. Each oriented vacuum Pfaffian is strictly positive. [Coercivity and orientation](spatial_gap.md) · [Independent spatial review](spatial_review.md)

For two specified fields, divide each history's signed source polynomial by its own oriented Pfaffian. The sign of each resulting product equals the raw sign on these fields. In the table each entry gives the sign of the original directed denominator $c_1\tau_2-c_2\tau_1$ followed by the sign of the numerator $s_2\tau_1-s_1\tau_2$. The $c,s$ rows come from the first field and the $\tau$ row from the second. Products use exact rational interval arithmetic on the stored dyadic enclosures. The signs are the same at both endpoint masses.

| Period | Cold, cold | Cold, hot | Hot, cold | Hot, hot |
|---:|:---:|:---:|:---:|:---:|
| 36 | $+,+$ | $+,-$ | $+,+$ | $-,-$ |
| 39 | $-,+$ | $+,-$ | $+,+$ | $-,+$ |

In particular, on physical-size sampled fields the negative bare mass can have positive sea orientation while the ordered Ward kernel takes either sign. The cross terms have opposite numerator signs at both periods. They must both enter a symmetric two-history average. The table does not determine which sign dominates after spatial and temporal integration.

### Every positive weighting of the two stored fields

Let $r$ be the hot-to-cold weight ratio *after* including the sea weight. For $P$ or $\widehat\delta$ from the table, its average under two independent draws is

$$
\frac{P_{\rm cc}+r(P_{\rm ch}+P_{\rm hc})+r^2P_{\rm hh}}{(1+r)^2},
$$

with the corresponding denominator entries used for $\widehat\delta$. The two letters label the ordered draws. At $N=39$ the three numerator coefficients exceed $8/10^{15}$, $16/10^{15}$ and $8/10^{15}$ at each mass. Thus the normalized numerator exceeds $8/10^{15}$ for every $r\ge0$, including the relative positive sea weighting on this two-field support.

At $N=36$ the numerator polynomial has positive constant and negative quadratic coefficient. Its two real roots have opposite signs since its discriminant is positive and its root product is negative. At each mass exact interval substitution gives a positive value at $r=4/3$ and a negative value at $r=3/2$. The unique positive root lies strictly between them. Subtract $(7/10^{14})(1+r)^2$ from the denominator polynomial. Its quadratic coefficient is negative and its value is positive at both endpoints, so concavity proves $\widehat\delta>7/10^{14}$ throughout this closed interval after normalization. This zero varies the mixing weight at a fixed mass. The integrated physical mass condition remains open. [Exact coefficient replay](replay_periods.py)

## Complete sea correction on one link

Twelve inverse columns give the rank-eight update on a temporal link disjoint from the source and sink clovers. Its normalized signed Pfaffian and cofactor are polynomials, including at singular replacement links. Exact angular cubature in real arithmetic integrates this conditional sea dependence. On the four stored fields its binary64 estimate of the conditional vacuum ratio lies between $997/1000$ and $1$ at both masses. The exterior field still retains its own Pfaffian. The outward-rounded certificates concern the original fixed-field readouts. [Cubature and normalization](conditional_review.md) · [Quadrature driver](conditional.py)

## Reproduction

Use Python with NumPy, SciPy and SymPy, a C++17 compiler, and the pinned source objects for the direct reference checks. The compiler command for the cluster certificate was `g++ -std=c++17 -O3 -fopenmp -fno-fast-math -ffp-contract=off`. The gauge generator uses the standard library's random-distribution implementation and the OpenMP thread layout. The stored rows replay independently of a fresh gauge generation.

```sh
python3 -B replay_periods.py
python3 -B check_link.py
python3 -IB certify_check.py --side 3 --spatial-endpoint -1
python3 -IB certify_check.py --side 4 --spatial-endpoint 1 --openmp --cxx g++
```

The [temporal marginal theorem](temporal_marginal.md) separately gives positivity of the signed vacuum after spatial integration for every prescribed temporal field on a shrinking negative mass interval along logarithmic running. [Independent review](../reviews/temporal_marginal.md)

The [positive finite-range sea and normalized source comparison](local_sea.md) carries the full $2k$-row error through the recovered October gauge push. [Kernel-checked push](OctoberSeaError.lean) · [Independent review](../reviews/local_sea.md)

The [global log-Pfaffian measurements](full_sea.md) use 64 probes per physical field at each endpoint. The cold-minus-hot empirical log-weight differences exceed 10000 at both masses and periods.

The [exact local Gibbs and Metropolis calculations](dynamical_sea.md) give volume-linear expected arithmetic work per sweep at fixed positive mass. The all-direction result at negative running mass uses the stationary absolute sea and the spatial box probability bound. [Independent conditional sampler](../reviews/bond_sampling.md) · [Independent complexity review](../reviews/local_metropolis.md)

The [two-pulse construction](translated_flux.md) has exact mass ratio $(1+m-(1+m)^{-1})/2$ on its full translation orbit. The [rotating electric construction](rotating_flux.md) has a regular root on one open event after observation of either or both complete October outputs. Its [spin traces](check_rotating_flux.py) and the [separate mathematical review](../reviews/rotating_flux.md) include the original point source. The [terminal plaquette class calculation](../reviews/october_class_bits.md) also gives a uniform finite-depth likelihood bound for high-frequency observations.

The [one-bond cylinder estimates](ward_fibers.md) can be replayed with `python3 -B replay_fibers.py temporal_bond_fibers.xz`. The [eight pairs of endpoint records](temporal_bond_fibers.xz) include the twelve point-source solves and contractions with all three sinks.

The [local mass-profile bound](mass_profile.md) applies on the unrestricted gauge space, before or after an October observation. Its exponent counts the sites where the mass changes. [Independent review](../reviews/mass_profile.md)

The [four-translation certificate](center_root.md) gives a unique mass zero on the measured non-Abelian field after integrating every fundamental center sign. The [rotating-flux projection](center_lifts.md) integrates the same center variables on an open adjoint event at every admitted period.

Averaging the [complete spacetime orbit](complete_orbit.md) of the same measured field gives a strictly negative numerator and denominator throughout the cap, also after the stated October observations. Its ratio exceeds $17/50$ on the full open orbit neighborhood.

The [two Cartan constructions](../reviews/full_orbit.md) give both signs of the mass-ratio slope on complete translation orbits, including the original point source. The [exact center-price fixture](check_surface_prices.py) also checks the Wilson plaquette energy and both cube iterations on noncommuting dyadic unit quaternions.

The [physical orbit weights](physical_orbit_measure.md) use all sixteen field digests, the original Wilson action, every center lift and a deterministic log-Pfaffian bound at each mass. They control the Ward ratio on an open union of the cold and hot neighborhoods even with 2,600 temporal adjoint links free on the period-36 hot region.

The [hopping trace records](hopping_moments.md) enclose the fourth and sixth moments on each of sixteen measured gauge fields. The [uniform hopping expansion](../reviews/uniform_hopping_pressure.md) bounds the positive-mass log pressure error on the unrestricted gauge space and after the recovered October gauge push.

At period 36, [two pairs of full center orbits](physical_mass_transversality.md) suffice to realize any prescribed mass in the cap as a simple Ward zero on a mass-independent open event. The two bare weights stay fixed through mass differentiation. [Exact coefficient replay](replay_heavy_orbit.py) · [Independent fixed-mass test](../reviews/replay_fixed_mass_fixture.py)

At every physical period, [three temporal pulses](pulse_orbit_mass.md) realize any prescribed mass as a simple zero on a fixed open event. One pulse-amplitude prescription yields distinct asymptotic masses for the regular zero and the pole on the same sequence of events. [Exact finite replay](check_pulse_orbit.py) · [Independent calculation](../reviews/pulse_orbit_mass.md)

At period 39 the same two measured cold fields, with all 39 origins per field and every center lift, give two positive odds crossings at each mass of the full closed cap. At least one has physical mass slope larger than $1/23$ in absolute value at fixed bare weights. [512-cell slope calculation](../reviews/replay_full_dual_slope.py) · [Both crossing intervals](replay_double_odds.py) · [Correlated derivative certificate and analytic proof](../reviews/double_odds.md)

[Two temporal links](paired_temporal_fibers.md) give strict signed corrections to all sixteen integrated vacuum products. At period 39 the translated two-exterior numerator has two regular zeros as the mixing odds vary.

At the [fixed positive endpoint](../reviews/positive_endpoint_frequency.md), both physical spin projections select the rest frequency $\log(2593/2592)$ at time $N/3$. The [electric and magnetic spin ordering](positive_mass_spin_order.md) gives the positive Ward quotient at growing fine gaps and the exact remaining sign test at physical separation. The [strict subpole spectrum](../reviews/subpole_projected_spectrum.md) and [separated axial zero](../reviews/axial_mass_subpole.md) use the same original thermal seam.

At the same [positive endpoint](positive_endpoint_spatial_tube.md), a Dirichlet valence tube with a sublinear spatial radius suffices at physical separation in units of the smallest projected spin norm. The [odd thermal parity and ground energy](../reviews/positive_endpoint_parity.md) and the [spin-derivative formula](../reviews/positive_endpoint_spin_derivatives.md) isolate the remaining endpoint overlaps. At periods 36 and 39 the [48-sweep four-line calculation](late_temporal_fibers.md) integrates 60 and 64 freely varying temporal bonds per history with physical cold-to-hot odds.
