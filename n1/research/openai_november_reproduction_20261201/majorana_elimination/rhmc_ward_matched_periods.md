# Matched sea and valence Ward readings on periods 39, 42 and 45

At stiffness $4\log N$ and physical separation $N/3$ on the original thermal torus of period $N$, run one adjoint Majorana RHMC sea at each bare mass $-1/2592,+1/2592$, with the valence mass matched to that sea. Form the full Ward mass from the three original rows as in the [period-36 calculation][prior]. The [November QCD calibration][qcd] uses its physical rows on one sea trajectory. Changing only the valence mass in this experiment would drop the sea response.

For each field average each row over the indicated source times. Average the oriented numerator and denominator over all ordered pairs of distinct starting seeds at that endpoint, then divide. For the secant subtract the lower-mass ratio from the upper-mass ratio and multiply by $1296$, the reciprocal of the endpoint separation. Each matched pair of simulations starts from the same initial seed and gauge field at both masses. Rows at different origins of one gauge field and pairs sharing a seed have common data.

| Period | Seeds per mass | Accepted / attempted per mass | Four-origin secant | Common origin-zero secant |
|---:|---:|---:|---:|---:|
| 39 | 4 | 8 / 8 | $[1.08634,1.12602]$ | $[1.86025,1.88435]$ |
| 42 | 6 | 24 / 24 | $[0.67558,0.84363]$ | $[0.52269,0.74059]$ |
| 45 | 2 | 4 / 4 | incomplete | $[68.45469,70.12432]$ |

The four planned origins are $0,\lfloor N/4\rfloor,\lfloor N/2\rfloor,\lfloor3N/4\rfloor$. At period 39 the first two and first three seeds give four-origin secants $[-0.06246,-0.02064]$ and $[-0.86283,-0.74595]$. With all four seeds the numerator and denominator are negative at both endpoints. Deleting one seed gives $[0.97605,0.99271]$, $[0.53281,0.58285]$, $[1.13550,1.16331]$ and $[-0.86283,-0.74595]$ in seed order. At period 42 both determinants are positive and all six deletions give a positive secant.

At period 45 the two upper Slurm jobs 6080717 and 6080718 were killed with exit 137. The first produced origins 0, 11 and 22; the second produced origin 0. Both lower records contain all four. The common-origin result uses one unordered pair at each endpoint. The lower and upper Ward ratios lie in $[1.01560004,1.01621787]$ and $[1.06903785,1.06970832]$, respectively. All raw records, including the additional available origins, are in the [compressed receipt][data].

**Regulator and error.** Both odd periods use the full Wilson operator, two trajectories of length $0.08$ with six outer steps and spatial gap cover side three. Period 42 uses even–odd preconditioning, four trajectories of length $0.12$ with seven outer steps and cover side two. The pinned [HiRep action][hirep] uses exponent $-1/4$ on the squared Hermitian operator. The input has three sea-side mass slots. Its gauge filename prints the opposite mass sign; the action log and all four valence solves fix the actual assignment. All 24 configuration digests are distinct. On every included field the certified spatial floor exceeds $1/100$, giving positive Pfaffian orientation by continuation. The intervals enclose arithmetic and solve error on these specific first checkpoints. The equilibrium uncertainty, the unrestricted signed endpoint signs and the critical mass remain open.

Human operator Li Botao, OpenAI Codex calculation, independent internal OpenAI Codex review by `scope_review`. Run `python3 -IB check_rhmc_ward_matched_periods.py` for the [dyadic replay][check]. It checks start and mass headers, boundary conditions, time origins, field digests, residual and row certificates before forming the ratios. [Issue 107][issue]

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[prior]: rhmc_ward_matched_endpoints.md
[qcd]: ../qcd/MASS_BRIDGE.md
[hirep]: https://github.com/claudiopica/HiRep/tree/57bac424dec078bbccb0d3eeb7e32a027d023685
[data]: rhmc_ward_matched_periods.json.xz
[check]: check_rhmc_ward_matched_periods.py
