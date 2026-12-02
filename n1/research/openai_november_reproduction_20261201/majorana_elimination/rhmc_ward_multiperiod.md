# Original Ward readings on 47 interacting configurations

Wilson–Majorana B08, [Issue 107][issue], input [8555b1d9][input]. Human operator Li Botao. OpenAI Codex, computation. These are the complete common prefixes collected from the first fifteen allocated chains at $m=-1/2592$, stiffness $4\log N$ and physical time $j=N/3$. They include the [first eight period-36 configurations][first]. The staggered Slurm allocations determine the available prefix: five checkpoints for all eight $36^4$ chains, one for the three allocated $42^4$ chains (seeds indexed 0, 2, 3), and one for all four $48^4$ chains. The other three $42^4$ jobs expired in queue before allocating a node and were resubmitted with the same seeds.

The original gauge field was measured after every four rational hybrid Monte Carlo trajectories. The pseudofermion exponent is $-1/4$ on $D^\dagger D$ with the adjoint thermal Wilson operator. Trajectory length is $0.12$ and the number of outer Omelyan steps is 6, 7 and 8 at the three respective periods. All use three inner steps. Four source time origins on each configuration give 188 complete original Ward measurements. The original spatial Neumann certificate exceeds $1/100$ for every one. Adding the mass to its Hermitian-part bound leaves a gap at least $1/100-1/2592>0$ throughout the path from zero to the measured mass. Continuation from positive mass fixes the positive Pfaffian sign on all 47 configurations. [Normalization, solver and sign argument][first]

Within each chain average the four origins and all included checkpoints for each row. For two distinct chains symmetrize the two products with the first and second chain interchanged before averaging over chain pairs. The numerator uses the mixing and supercurrent rows, the denominator the full clover and mixing rows, with the [original ordering][first]. All intervals in the table have been multiplied by $10^{18}$ and rounded outward to integers.

| Period | Accepted proposals | Distinct chain pairs with positive / negative numerator | Mean paired numerator | Mean paired denominator |
|---|---:|---:|---:|---:|
| 36 | 156/160 | 6 / 22 | $[-11971873,-11971608]$ | $[-29142273,-29141667]$ |
| 42 | 12/12 | 2 / 1 | $[427881,427937]$ | $[1362800,1362915]$ |
| 48 | 16/16 | 6 / 0 | $[150784,150815]$ | $[367515,367569]$ |

At period 36, each of the five individual checkpoints also gives strictly negative means for both paired determinants across the eight chains. The intervals bound arithmetic and solver error on the stated data. Successive checkpoints in a chain are correlated and distinct pairs share seeds. These measurements do not determine thermalization, sign frequency in the ensemble, or the original integrated B08 endpoint sign.

The [compressed driver rows](rhmc_ward_multiperiod.json.xz) contain initialization, proposal logs, configuration digests, four-origin Ward certificates and Slurm job IDs. Each stored prefix is bound by its SHA-256 digest. The [exact replay](check_rhmc_ward_multiperiod.py) reads the recorded binary64 interval endpoints as rationals and reproduces all entries with `python3 -IB check_rhmc_ward_multiperiod.py`. The intermediate binary gauge fields are represented by their checkpoint digests in this receipt. OpenAI Codex internal reviewer `scope_review` compared all fifteen stored prefixes byte for byte with the source rows, checked their Slurm job IDs and independently reproduced the six intervals and all three sign counts.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/8555b1d90992602c7bcf55c8dde67a19d58ef7c3
[first]: rhmc_ward_first_batches.md
