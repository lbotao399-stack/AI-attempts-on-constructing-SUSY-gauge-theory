# Heavy Wilson patch spectra on saved physical-period histories

Li Botao, human operator. OpenAI Codex, Wilson–Majorana B08, [Issue 107](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107). The operator is the original thermal Wilson matrix at **valence mass $-1/2$**. The input fields are final available checkpoints from the [negative sea-mass RHMC runs](rhmc_ward_start_mixtures.md) at sea mass $-1/2592$ and stiffness $4\log N$. The archived link quaternion is normalized before taking its adjoint action. The measurements retain the start history of each chain. Equilibrium weights and the heavy-mass Pfaffian signs are unknown.

## Exhaustive upper count on one field

On the $36^4$ field with SHA-256 `6ae0a1c87b93d06849b1e776161bb03c182dfe29a43e1bfee3071f3a281c0477`, test all $18^4=104976$ centers of the spacing-two partition. Each patch has 972 input coordinates and its full one-hop output halo. The [integer verifier](verify_heavy_patch_rank.py) rounds twice the local Wilson stencil to a grid of spacing $1/B$, $B=2^{19}$. Each adjoint matrix changes in norm by at most $3/B$, and the local Wilson matrix by at most $13/B$ including its diagonal. Its square changes by at most $170/B$, since its norm before rounding is at most $4+7\sqrt2/4$.

The floating eigensolver proposes a low-rank lift. The verifier rounds its columns and the trial Cholesky factor to integers and checks the Hermitian diagonal-dominance margin in the exact residual Gram matrix. The minimum lower integer was $2300518918901>2268099248128=(33/16+170/B)(2B)^2$. All 16 production shards passed this threshold.

| Upper bound on the number of local eigenvalues below $33/16$ | Patches |
|---:|---:|
| 12 | 40,950 |
| 14 | 56,693 |
| 16 | 7,262 |
| 18 | 71 |

By the [exact localization identity](heavy_patch_reduction.md), the physical square on this field has at most
$$
 12(40950)+14(56693)+16(7262)+18(71)=1402572
$$
eigenvalues below $1/8$, out of $12\cdot36^4=20155392$. The one-box physical trial separately gives a strict upper bound $117829/10^6$ on its least eigenvalue. Charge pairing gives at least two modes below $1/8$ there.

## Certified lower counts on individual fields

Use the [disjoint-cube min-max argument](heavy_local_spectral_tail.md). Each box has $2\ell-1$ interior sites on each axis, one extra row of output sites on either side, and a zero-extended trial on the original torus. The floating Lanczos iteration proposes the vector. The outward interval postpass applies the original operator at $-1/2$ to the vector and returns a numerator upper bound and a strictly positive norm-squared lower bound as binary hexadecimal numbers. The rational replay divides these exactly. A threshold crossed by a trial proves an eigenvalue upper bound even with a nonzero Lanczos residual.

The table gives certified **lower bounds** on complex mode counts for individual hot-start fields. It takes the larger lower count from separate packings at each threshold. Different packings on the same field can overlap. The 710 trials comprise 20 packings of 14 distinct fields. The seven cold-start fields returned zero lower counts at $1/8$ in those packings. A cold-start field nevertheless passed the separate larger-box test above.

| Period | Chain | Below $1/8$ | Below $1/32$ | Below $1/64$ | Below $1/256$ |
|---:|---:|---:|---:|---:|---:|
| 36 | 1 | 32 | 20 | 8 | 4 |
| 36 | 3 | 32 | 26 | 18 | 2 |
| 36 | 5 | 32 | 28 | 10 | 4 |
| 36 | 7 | 32 | 26 | 12 | 2 |
| 42 | 3 | 150 | 34 | 22 | 8 |
| 48 | 1 | 162 | 66 | 34 | 14 |
| 48 | 3 | 162 | 58 | 32 | 12 |

The field in the $48$, chain 1 row has SHA-256 `b256824a61cc98b6278516f8082b5ea838120df5d92a538db88aabbd1ab67991`. Its $\ell=8$ packing gives the counts 162, 66 and 34 in the first three columns. Its $\ell=12$ packing gives the last count 14. The smallest upper bound in the latter packing is strictly below $1050/10^6$. These mode counts bound the modulus of undivided cofactors by the [source-compression inequality](heavy_local_spectral_tail.md). The sign of the two-history integral at $4\log N$ remains open.

## Reproduction

From this directory run the following commands, with NumPy and SymPy installed.
```sh
python3 -IB check_heavy_patch_identity.py
python3 -IB check_heavy_patch_data.py
python3 -IB check_heavy_field_spectra.py
```

The first checks polynomial and oriented Pfaffian identities. The second reconstructs fifteen finite patches from their stored link quaternions and validates their integer trial and rank certificates. Across 2240 production samples the floating local counts at $33/16$ sum to 15530, 5770 and 5788 at periods 36, 42 and 48 respectively. Only the fifteen archived patches have this stand-alone link replay. The third program authenticates the 16 exhaustive shard receipts and both physical trial campaigns, checks coverage and integer margins, and reconstructs the table.

To rerun the field calculation on the original HiRep archive, build the driver with a C++17 OpenMP compiler and LAPACK. Supply the input field with the indicated SHA-256. Its binary links are held on the cluster. The compressed receipts record the checked bounds, not the full field or the floating trial vectors. On this branch the following invocation regenerates the chain 1, period 48, spacing-eight packing:
```sh
python3 -IB build_heavy_patch_trial.py /tmp/heavy-wilson-build
python3 -B measure_heavy_packing.py "$FIELD" /tmp/heavy-wilson-build/spectra 8 180 213297 b256824a61cc98b6278516f8082b5ea838120df5d92a538db88aabbd1ab67991
```

The last command requires the matching archive. Different compilers or thread counts can propose different vectors; each new vector receives its own interval check. Independent internal OpenAI Codex reviewer `scope_review` checked the mixed-period localization, physical trial postpass, disjoint-cube count, source-compression bound and all 104976 integer rank records.
