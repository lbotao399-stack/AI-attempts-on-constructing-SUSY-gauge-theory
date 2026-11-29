# Endpoint masses on the side-six thermal lattice

Issue 149, Wilson–Majorana B08.3, 28 November 2026 Pacific time. Human operator Li Botao. Computation and replay by OpenAI Codex. The endpoint pilot used all 216 spatial origins on the $6^4$ lattice, time separation two, and stiffness $\beta=4\log 36$. The score criterion starts at period 36.

At each of the three masses $-1/2592,0,1/2592$, all 18,223 recorded production steps had positive vacuum Pfaffian sign. The 96 chains comprise 48 cold and 48 hot starts. Each had 96 pure-gauge warm-up sweeps. The archive contains 18,223 production steps, 96 initial observations and 12 separate pilot records. The largest recorded trial solve residual was less than $1/10^{15}$. Correlated chain steps can repeat a field.

For each mass, retain the complete probe in the sampler's six channels $c_1,c_2,\tau_1,\tau_2,s_1,s_2$. First average each recorded binary64 channel exactly through a common window within a chain. For two distinct chains in a given order, form $c_1\tau_2-c_2\tau_1$ and $s_2\tau_1-s_1\tau_2$ with the first factor in each product from the first chain. Average over all ordered pairs in each of the four start combinations. There are $48\cdot47$ pairs in each same-start group and $48^2$ in each mixed group. The final two-history estimate weights each of the four groups by $1/4$.

| Common steps | Masses tested | Negative denominator group means | Negative numerator group means |
|---|---:|---:|---:|
| 1–16 | 3 | 12/12 | 12/12 |
| 17–32 | 3 | 12/12 | 12/12 |
| 33–64 | 3 | 12/12 | 12/12 |
| 65–128 | 3 | 12/12 | 12/12 |

In every one of the 48 mass, window and start-group combinations, the empirical numerator divided by its denominator lies strictly between $7/8$ and $31/10$. This interval survives arbitrary convex reweighting of the four start groups at a given mass and window. Indeed both determinants are negative in every group, so the quotient of the weighted sums is a convex average of their individual quotients with weights proportional to the original weights times the absolute denominators.

On steps 65–128, at **both endpoints**, the empirical numerator from two hot starts had magnitude between 82 and 84 times the two-cold-start value. The numerator divided by the denominator in the equal-start mixture lay strictly between $1005/1000$ and $1006/1000$ at each of the three masses. The inequalities concern the exact rational replay of the stored observations. Equilibrium at side six and signs of the original $N\ge36$ integral remain open.

**Reproduction.** The execution bundle used the six Python modules in the [source directory](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/ward_ensemble). The sole module change was the mass spacing in `bounded_ward.py`, from `Fraction(s, 5184)` to `Fraction(s, 2592)`. The center was zero, the proposal refresh fraction and Haar-proposal probability were both $1/64$, and all origins were enabled. The row exporter checked the full source-site list length before recording its size. Three successive returns were checked against per-stream SHA-256 and per-row CRC32 before concatenating by seed and step. The [retained rows](endpoint.rows.gz) contain the original JSON and CRC32 for each observation. The [exact fractions](determinants.json) can be regenerated with Python 3.11 or later:

```sh
python3 -IB replay.py endpoint.rows.gz > replay-output.json
cmp replay-output.json determinants.json
```

**November 28 cost.** The final Slurm accounting for the day's B08 runs reported 1,644,560 allocated CPU-seconds, including an earlier static-line experiment. At the nominal rate of CNY 0.10 per core-hour, the day's total is CNY $20557/450$, or CNY 45.68 rounded to cents. The run records show 43 completed allocations, 13 failed allocations and 85 cancellations with zero allocated CPU-seconds. Of 49 large endpoint requests, 48 exhausted their immediate-allocation window with nodes busy. All 40 smaller replacement requests completed. The amount comes from scheduler usage and the nominal tariff.

[Independent AI replay and source comparison](review.md). Across the production steps, 17,851 of 17,953 Wilson proposals and zero of 270 independent Haar proposals were accepted.
