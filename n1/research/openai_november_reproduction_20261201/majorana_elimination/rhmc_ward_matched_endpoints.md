# Varying the sea and valence mass together on four matched seeds

Wilson–Majorana B08, [Issue 107][issue]. Human operator Li Botao. OpenAI Codex calculation. At lattice period $N=36$, stiffness $4\log36$ and separation $N/3=12$, start four independent seeds at each of the two bare masses $-1/2592,+1/2592$. Each matched seed uses the same pure-Wilson starting field, integration parameters and update seed schedule. Both the RHMC sea mass and the full Wilson valence mass take the specified endpoint value. The adjoint Majorana sea exponent on $D^\dagger D$ is $-1/4$. All other settings are those of the [original lower run][lower]. The HiRep filename prints the opposite mass sign in this convention. The action log, three mass slots in the input template, and all four valence solve headers fix the actual assignments.

The four starts used seeds 209969, 210225, 210481 and 210737, alternating 48 cold-start and 96 hot-start pure-gauge sweeps. Save every fourth trajectory and measure all three complete projected rows at time origins $0,9,18,27$. The spatial gap on every measured field exceeds $1/100$, so the Pfaffian is positive by continuation from nonnegative mass. All 40 configuration digests are distinct. The two endpoints share starting seeds and have different RHMC histories. At each prefix average over the four origins and included checkpoints within each seed. Then average the oriented numerator and denominator determinants over the six distinct pairs, using both orders. Divide the two means to form the measured Ward ratio. Its bare-mass secant is the upper ratio minus the lower ratio, multiplied by $1296$.

| Checkpoints per seed | Accepted at each endpoint | Lower Ward ratio | Upper Ward ratio | Matched secant |
|---:|---:|---:|---:|---:|
| 1 | 16/16 | [0.39263842, 0.39267562] | [0.39366727, 0.39370356] | [1.28519, 1.38040] |
| 2 | 32/32 | [0.41254186, 0.41256343] | [0.41337812, 0.41339898] | [1.05584, 1.11082] |
| 3 | 47/48 | [0.41332488, 0.41334625] | [0.41416150, 0.41418212] | [1.05657, 1.11099] |
| 4 | 63/64 | [0.41360891, 0.41362937] | [0.41441160, 0.41443128] | [1.01379, 1.06578] |
| 5 | 77/80 | [0.41421575, 0.41423576] | [0.41498960, 0.41500882] | [0.97699, 1.02782] |

Both mean determinants are strictly negative at every prefix and endpoint. In the final row, multiplying the lower numerator and denominator by $10^{18}$ gives $[-8939575,-8939357]$ and $[-21581405,-21580885]$. The corresponding upper intervals are $[-8837498,-8837292]$ and $[-21295214,-21294723]$. Deleting one seed at a time changes the final secant to $[1.04028,1.07637]$, $[-1.07495,-0.62670]$, $[0.98830,1.02108]$ and $[-1.76984,-1.33284]$ in the seed order above. The first three cumulative prefixes give a positive secant after every deletion. Overlapping pairs share seeds and successive checkpoints are correlated. All intervals enclose solve and arithmetic error on these specified samples. Thermal sampling uncertainty and the unrestricted signed Ward numerator remain open.

The [compressed upper records](rhmc_ward_matched_endpoints.json.xz) and the [published lower records][lowerdata] include initialization, field digests, action diagnostics and certified rows. Upper Slurm jobs were 6078179–6078182. Run `python3 -IB check_rhmc_ward_matched_endpoints.py` for the [exact replay](check_rhmc_ward_matched_endpoints.py). Internal OpenAI Codex reviewer `scope_review` independently reproduced all five secants, the acceptance counts and final deletion signs. The earlier two-checkpoint conclusion that the full-sample secant exceeded one no longer holds at five checkpoints.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[lower]: rhmc_ward_first_batches.md
[lowerdata]: rhmc_ward_multiperiod.json.xz
