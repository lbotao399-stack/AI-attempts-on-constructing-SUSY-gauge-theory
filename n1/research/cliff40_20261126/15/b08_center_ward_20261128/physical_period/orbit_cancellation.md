# Two-history sign fluctuations over the entire period-45 mass interval

Issue 149, B08.3, Li Botao / OpenAI Codex. Use the 48-sweep hot and cold period-45 tubes at $\beta=4\log45$, temporal separation 15, and radius $2^{-70}$ in normalized link chord. Each history independently draws from the same mixture of the two original positive vacuum restrictions. Its hot probability can take any value, including the posterior at each mass for a fixed bare prior. Use the original spatially averaged source and summed sink in each history. For two draws write $P=s_2\tau_1-s_1\tau_2$, $D=c_1\tau_2-c_2\tau_1$ for the vacuum-divided ordered integrands: the first history supplies $s,c$, and the second supplies $\tau$. Their expectations are the corresponding two-history products divided by the squared restricted vacuum.

For **every** real proposed fitted mass $x$, either sign has the following probability:
$$
 \begin{array}{c|c|c}
  \text{bare mass interval} &
  \Pr[P-xD>10^{-13}(1+|x|)] &
  \Pr[P-xD<-10^{-13}(1+|x|)]\\ \hline
  |m|\le1/2592 & \ge 54/2025 & \ge54/2025\\
  |m|\le9/256 & \ge14/2025 & \ge14/2025 .
 \end{array}
$$
In particular this sign fluctuation persists if the fitted mass equals the ratio of the two nonzero-denominator integrated expectations.

## Counts and normalization

The [cold mass curves](ward_running_cold_curve.xz) cover time origins 1 through 30. Together with the [anchor curves](wide_mass_curves.xz) and the [hot archive](ward_running_hot_curve.xz) there are 31 cold and all 45 hot origins. The six row intervals of each curve intersect the independent direct evaluations at both running masses (912 intersections). Each row is enlarged by $2^{-43}$ by the existing gauge-tube estimate at the original time origin; translations carry the antiperiodic seam with them. [Row and neighborhood bounds](running_time_orbits.md)

For any pair of fields in the two tubes, choose matching anchor translates before averaging the two independent uniform time shifts. At every fixed bare mass there are $45^2=2025$ equiprobable pairs of shifts. The table counts pairs for which the indicated signs hold and **both** magnitudes exceed $10^{-13}$. Columns refer to the signs of $(P,D)$ in that order. Within each row the same lower counts apply on the whole indicated bare mass interval. The 14 missing cold mass curves contribute zero to these lower counts. The denominator includes all their shifts.

| Bare interval | First, second starts | $+,+$ | $+,-$ | $-,+$ | $-,-$ |
|---|---|---:|---:|---:|---:|
| narrow | cold, cold | 162 | 54 | 56 | 197 |
| | cold, hot | 275 | 149 | 242 | 309 |
| | hot, cold | 509 | 51 | 37 | 583 |
| | hot, hot | 679 | 197 | 129 | 836 |
| broad | cold, cold | 80 | 15 | 14 | 102 |
| | cold, hot | 193 | 99 | 170 | 212 |
| | hot, cold | 442 | 17 | 18 | 504 |
| | hot, hot | 645 | 133 | 80 | 736 |

Intersecting the actual witness bit masks across all 32 broad cells gives fixed origin pairs valid simultaneously throughout the interval. In the same four column orders the counts are $(75,14,14,97)$, $(179,90,163,204)$, $(405,10,11,484)$ and $(605,114,62,697)$ respectively. These fixed pairs suffice for the same broad probability bound.

The tube measures are individually translation invariant, so adjoining these two independent uniform shifts leaves their law unchanged. If $\theta$ is the normalized hot probability, mix the four counts with weights $(1-\theta)^2,\theta(1-\theta),\theta(1-\theta),\theta^2$. Each column is bounded below by the minimum of its cold-cold count, its mean cross count and its hot-hot count. Every column thus has probability at least $54/2025$ on the narrow interval and $14/2025$ on the broad interval. Choose the two opposite orthants in which the two terms of $P-xD$ have the same sign. This proves both probability bounds without assuming a vacuum odds ratio.

For any real linear combination $uP+vD$ the same proof applies with threshold $10^{-13}(|u|+|v|)$ unless both coefficients vanish. If two opposite tails of a variable each have probability at least $q$ beyond $\pm h$, then its variance is at least $2qh^2$. For a mean in $[-h,h]$ add the two lower contributions $q(h-\mathbb E X)^2+q(h+\mathbb E X)^2$; for a mean outside that interval one tail already contributes at least $4qh^2$. Consequently on the narrow mass interval the covariance matrix of $(P,D)$ has least eigenvalue at least $(108/2025)10^{-26}$. On the broad interval the bound is $(28/2025)10^{-26}$. These statements concern fluctuations of two independent spatially averaged readouts on the invariant restriction. The signs of their unrestricted expectations still require the gauge complement.

The [exact replay](replay_orbit_cancellation.py) encloses the narrow interval in one mass cell and the broad interval in 32 closed cells. It rounds each enlarged row endpoint outward to multiples of $10^{-21}$ and forms ordered products with integers. The complete 74-job archive had SHA-256  `e3a1c0ea1d6f03320e3cf5a1c921fa0c37c3df05682d51eaa80756d67554fbfc`; the 30-record cold-only extract has SHA-256 `1208ed3a8a017a46f076a29732e77caa9e05f4d5bf11ffb3e07628bf58bbaaa2`. All 74 jobs exited zero. The experiment identifies fields by generator keys, stream settings and the repeated kinetic floor. The archives contain no raw-link digest for this pair.

[Independent integer orthant replay](../reviews/running_mass_exclusion_scope.md)
