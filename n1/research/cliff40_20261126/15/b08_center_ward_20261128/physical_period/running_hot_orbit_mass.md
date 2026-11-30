# The complete period-45 hot orbit has a strictly decreasing negative Ward quotient

Issue 149, Wilson–Majorana B08.3, Li Botao / OpenAI Codex. Use the 48-sweep hot-start field at period 45, seed 30004501, $\beta=4\log45$, thermal separation $t=15$ and the original antiperiodic gluino. On the gauge- and spacetime-translation-invariant open link-chord neighborhood of radius $2^{-70}$ of this orbit, normalize by its restricted positive physical vacuum. For the mass coordinate $m$ in the whole closed interval $[-9/256,9/256]$, the two independent physical histories give
$$
 13942 < 10^{18} P/Z^2 < 61219,\qquad
 -576179 < 10^{18}\widehat\delta/Z^2 < -77816,
$$
$$
 -1843 < 10^4 P/\widehat\delta < -1029,\qquad
 -24898 < 10^4\partial_m(P/\widehat\delta)< -2927.
$$
In particular the simple [origin-zero root](wide_mass_root.md) disappears after the full time-translation average. These are finite restricted integrals. The cluster sampled the two distinct starts separately.

For each origin use the six certified row polynomials in $m/(9/256)$ together with their own value and derivative remainder bounds. Average the coefficient intervals, setting coefficients beyond a polynomial's actual degree to zero. Average all 45 remainder bounds without zero padding any remainder. Only then take the two independent-history products of rows. On each of 128 closed cells the [interval replay](replay_running_orbit_curves.py) differentiates the two products and divides by the square of the enclosed denominator. The mass derivative converts from normalized coordinate by the factor $256/9$. Its strict upper bound makes endpoint evaluation sufficient for the displayed quotient range.

The open-set value and normalized derivative enlargements are $2^{27}2^{-70}$ and $2^{31}2^{-70}$ in the normalized coordinate, respectively, from the [source, inverse and Pfaffian covariance bounds](wide_mass_root.md#original-signed-conditioning-on-an-open-set). For the time-invariant domain average the complete time orbit of each readout fieldwise first. The log-Pfaffian mass derivative is identical at all translations of the anchor because its trace is unchanged by seam transport. Subtracting this common trace and the common orbit-averaged anchor readout in the covariance gives the same two enlargements for the normalized integrated mean. The positive massless kinetic floors exceed $1/20$ at every recorded origin, so the broad cap has uniform positive Pfaffian orientation on this tube.

The [44 nonzero origins](ward_running_hot_curve.xz) and [degree-16 origin zero](wide_mass_curves.xz) use the same cluster worker with SHA-256 `1b59ac6d0c5b6cfe3084373aad137bb1133c35b195d1257647e484270d532236`. The nonzero origins use degree 11. Their archive SHA-256 is `26e5f686fcfd8a89721cf71f9eaf8e257f43942ed173c6e05e3730235258aa4f`. All 540 intersections with the independent direct row intervals at $m=\pm12/(25\beta)$ passed. Field identity relies on the generator key, 32 static streams, thread settings, the common kinetic floor and post-generation translation. These archives carry no link-buffer digest. [Direct thermal-orbit checks](running_time_orbits.md)

Run `python3 -B replay_running_orbit_curves.py` in this directory to reproduce the four bounds.
