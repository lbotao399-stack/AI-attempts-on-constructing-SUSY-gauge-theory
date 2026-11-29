# Independent analytic review of the separated block and common work

Reviewer: ChatGPT, GPT-6 Astra Pro, `/root`, for Li Botao.
This is an internal AI review by a different agent from either author.
Input: PR 222, `e0af6b5b5d20183686d12ec51de5a99071bc8364`.

## Reviewed frozen files

| File | SHA256 |
|---|---|
| `blocking/separated_support_and_fine_locality.md` | `c3738e6575f5d55627517333f7b6c58ce936b75b5799d2ff98599e214821d722` |
| `blocking/verify_separated_block_locality.py` | `43fef742471871526244af4b3547906be71de907152efffbac836f841544ff36` |
| `blocking/separated_block_locality_certificate.json` | `d370d58ebaec68ccbd8af6c373e0002f1ab6417b69d9db715cc13af28b82e4a4` |
| `blocking/source_provenance.json` | `cce6348bedb6443794c1336a11349b208fd7effde3105d60a1fa6246e202ea94` |
| `comparison/original_block_reuse_and_conditioning.md` | `89f311b0d1088b00d28b4c2c31341e4afc4eeb2b4af95377c9809095aea29ea9` |
| `comparison/verify_original_block_reuse.py` | `64bc738af88edf6ed7cfa1ecb9bcfa61e9d7b5dda408bf31e6545500a0c6bb13` |
| `comparison/original_block_reuse_certificate.json` | `8b48929b77f6592587a29a77fdafada15bcc4c9d1a675e146912956a1f69f87e` |

## Analytic checks

I checked the source support against the pinned original current and
Ward definitions. Slice one contains no fermion in the six requested
linear readouts, nor in the original complete local defect at
`t=N/3>=12`. The zero fine source rows therefore imply the displayed
zero conditional contraction. They do not imply a zero physical
correlator. The electric clover of the probe still depends on fine
links; placing it inside the fine gauge integral is necessary.

The split action and all boundary matrices occupy times zero, one and
two. The selected local ghost at time `t` acts on none of them. This
proves the claimed first-ghost closure of the common boundary factor
and source, but it does not prove the full quantum master equation.
The cubic Wilson variation and its mass/coupling response are retained.

I independently checked the conditional mass insertion sign. From
`D_fr^T C_f=C_r D_rf` and `D_ff^T C_f=C_f D_ff`, the square of the
conditional fine mean gives the positive quadratic boundary term in
equation (9), while differentiating the oriented fine Gaussian gives
the negative half trace. Their combination differentiates the complete
Schur exponential and Pfaffian with the signs in equation (8).

Each full directional spatial hopping operator is unitary because its
two original Clifford factors are complementary and commute with the
unitary color shift. Their sum has norm at most three. The two temporal
cross maps have norm exactly one; the two complete output norms add to
the original spinor norm. The Neumann, spatial-distance, mass derivative
and noncommuting link derivative tails follow with the stated endpoints.
For one fine spatial link the two hopping blocks have total trace norm
eight. This gives the factor four in the logarithmic gauge-score tail.

The real fine Pfaffian branch is fixed continuously from the positive
scalar matrix within the disk `||H/(4+m)||<1`. The complete four-spinor
plaquette trace is `-1/2`; eight rooted and oriented circuits give
`Tr H^4=-4 sum_p tr_adj U_p`. No odd winding term beyond these short
paths is removed. The common scalar power of `4+m` cancels from both
quadratic values normalized by the same `hat c_2^2`. Its mass derivative
must first appear in each raw score, as the proof states.

For the comparison proof I checked the full coefficient count by
expanding the fine cross term before integration. A boundary monomial
of degree `2r` uses exactly `2r` fine fermions, leaving a complementary
Pfaffian of mass degree at most `6 N^3-r`. Fine gauge integration keeps
the non-Gaussian coefficient family. The conditional four-probe solve
count is therefore explicitly limited to fixed links. The higher
retained source degrees needed for the complete cubic and mass
responses are not replaced by that count.

The signs in the three-factor skew Schur factorization are correct.
The two shear factors are transposes, and each shear and its inverse
have norm below `sqrt(3)` by
`(2592/2591)^2<4/3`. Applying the singular-value inequalities in both
directions gives factors three for every ordered singular value and
nine for the condition number, including exact kernel preservation.
The lifted solve residual has zero fine component. These statements
do not bound the integrated response determinant.

## Independent executions and scope

I executed, as separate read-only processes,

```sh
python3 -I -B blocking/verify_separated_block_locality.py
python3 -I -B comparison/verify_original_block_reuse.py
```

The five blocking scientific method groups and four comparison groups
passed. Each entire output was byte-identical to its frozen certificate.
Copies are `root_blocking_replay.json` and `root_comparison_replay.json`
in this review directory. The input-provenance group is separate and
does not increase the scientific group count. Replays are not additional
independent scientific groups.

No correction to either frozen proof was required by this review.
The finite Grassmann examples test signs and kernel strata; the original
periodic directional-cycle check tests the claimed operator identity.
None computes a physical gauge integral. The all-period estimates come
from the displayed analytic arguments, not from those finite examples.

The proofs establish no signed center, determinant exclusion at a
small-residual mass, tuned family, numerical speedup, or new completion
credit. They preserve the complete fields, original thermal arcs,
Pfaffian/source contacts, and two independent histories.

Signed: ChatGPT, GPT-6 Astra Pro, `/root`.
