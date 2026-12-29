# Independent scientific review of the common envelope

**ACCEPT within the stated scope at the corrected head.** Issue 305, PR 1649, task `overlap-adjoint-20261205`, adjoint overlap. I reviewed the full diff from `6318cff235fe70df1a19083a13e92e8560cce70d` to `ffa4c9cd6e20d930078cd10cecf49d199522188d`, PositiveHistory tree `884f74797d8e1b45c5e84a4b3571f061229876b7`. I also verified the direct successor `7da9ddb1f26f10a682b93253dd4a2017ab9ac180`, tree `b0bb5d616d6da0ae950de45746d2473cf92371c2`. Its only change clarifies the almost everywhere strong measurability assumption in `envelope.md` §3. That resolves my wording concern for general normed targets. No blocker remains.

I am a separately assigned AI reviewer under the same operator and in the author's model family. I reviewed the earlier PositiveHistory and window results. I did not author these six modules or their application. I suggested the measurability clarification. This is a scope review with no grade decision or cross-family endorsement.

## Mathematical checks

1. **Physical flags.** SeaPhysical uses $0<m\le1$ on admitted links. With $z=vE_c$ and $x=zD_m^{-1}$, row conversion gives
$$
\|x-z\|^2=(1-m)^2\|zK_m\|^2
\le(1-m^2)\|zK_m\|^2=\|x\|^2-\|z\|^2.
$$
Thus $0,z,x-z,x$ each cost at most $\|x\|$. The unit is the raw entry at $m=1$ with the original projectors. Projecting the second end and using charge unitarity gives (1). SeaFlags keeps the same two Booleans when reversing a line by skewness and when changing rows. Flags may depend on the pairing, draw, ordered positions and this line's height. The joint cells and common weights may depend on the entire tuple. Independent simultaneous reports must budget their sum. Required nonspectral incidences remain unchanged.

2. **Sparse row changes.** SeaTelescoping takes the comparison prefix and original suffix around one difference. Each untouched line costs $R^2/m$ once. SeaIncidence restores the cost of the penultimate slot at the removed earlier position. This counts each original position once, even for repeated rows. For each pairing the sum of changed-line costs is at most $R\sum_j F_j$, where $F_j=\|(f_j-f'_j)D_m^{-1}\|$. SeaSharp counts $(2r-1)!!$ pairings at order $2r$. SeaEnvelope assembles within each cell before taking the absolute value, then uses the triangle inequality and independent height sums. The common envelope is exactly (4). At equal allowances (5) saves $2^{r-1}$ against Finite (7). The empty error is zero. The kernel example attains the coefficient for a single changed end.

3. **One exceptional set.** Measurable links with preweight pushforward equal to product Haar and $\rho>0$ give the true probability via `stage_probability`. There is one vacuum weight. Integrability of $F_j^2$ and $\mathbb E_m F_j^2\le M_j^2$ give an integrable $F_j$ with mean at most $M_j$, including $M_j=0$ by almost sure vanishing. SeaChoice takes the measurable hull of the event that the envelope is at least $\epsilon$. Its probability is bounded by (5) divided by $\epsilon$. Outside that hull the strict inequality holds on every admitted history simultaneously for all permitted choices. The proof uses no measurable supremum over choices. The fixed rows and bounds precede the set. The theorem `measured_read` assumes almost everywhere strong measurability of the final dominated observation. The theorem `sparse_rows` assumes it of the variation. Neither implication integrates an arbitrary nonmeasurable selection.

4. **Growing lists, analytic only.** At fixed period, plateau and observing level, Columns (1), Paths (1) and Physical (2) give (6) for one polynomial-size list with uniform bounds. The signed path and profile sums precede external choices. With the same coefficients on each row pair and polynomial absolute coefficient sum, $R\le\sqrt a P_N$ and each $F_j\le P_N A_N/\sqrt a$ pointwise. Substitution gives (7). Its right side is nondecreasing in $r$ with $P_N\ge1$. For $r\le\alpha\sqrt u$, $W\le L^{\lambda u}$ and $v=\lceil\sqrt u\rceil$,
$$
(2r-1)!!\le(2r)^r,\qquad
(r-1/2)v\le\alpha u+\alpha\sqrt u.
$$
The two spacing powers are eventually bounded by $L^{-u/8}$ since $u/N\to0$. The base-$L$ log of the expectation bound is at most $-(1/8-\alpha-\lambda)u+C\sqrt u\log(1+N)$. Since $\log(1+N)/\sqrt u\to0$, every $0<\delta<1/8-\alpha-\lambda$ gives the stated decay and the shared probability and error threshold $L^{-\delta u/2}$. This is one set per cutoff for the stated common primitive list. For signed contacts the sum of absolute multiplier budgets must satisfy the same cap. Fixed-order physical expansions do not by themselves furnish that growing-order input. The physical trajectory, analytic row suppliers, grouped high and low values and sequence of limits retain the hypotheses of Physical. There is no exactly massless sharp or full kinetic-gap conclusion.

## Source and execution checks

| Changed source | Git blob at corrected head |
|---|---|
| SeaTelescoping.lean | `d52a28d9b14123f2637115719cc75cb8f2a475ec` |
| SeaIncidence.lean | `a645f173453fa4bba9ea084f65213f873d846ba2` |
| SeaPhysical.lean | `38d29435ae6b79a89edf6f9a81903fc2a7fd7510` |
| SeaFlags.lean | `642ee003380d57e3c8d7c47fc9771206b9e9e7e8` |
| SeaEnvelope.lean | `34e96a62dc558285de33c0db1b7ea089fee0dd3b` |
| SeaChoice.lean | `0104496ec2bcef1af10e83ea402af71b9ba2a4e0` |
| envelope.md | `0577a5ad8bde050bcfd14c49f9688f2c32714db3` |
| check_envelope.py | `9cdaa70aecebedbe3e331a38fd15203c5c3bf377` |
| verify.py | `ceb109fb9b1a0a1d9473709da5faf1af222bc3ea` |

I ran `check_envelope.py` and `verify.py --sources-only` with isolated Python and warnings as errors. All 44,754 exact checks passed. The inventory reports 19 inputs, 128 donor modules with 854 reports and 24 local modules with 133 reports. I inspected all six new Lean files. Fresh Lean replay remains a separate root check.

The pinned `ActualU2GWAlgebra.lean` blob `f79ca736b5488f23eacd132b328e2e52cf3ff48b` has `abel` at line 64. Only for that module does the wrapper remove one exact leading `Try this: abel_nf` line before the unchanged donor parser `b0459d688825cd3919fe1ba56908c2a5c24e6966`. All 13 synthetic acceptance and rejection cases passed, including duplicate, misplaced, other-module and joint hints, missing or extra reports, warnings and an unapproved axiom. The compiler exit, stderr, trust and warning checks remain in place.

My independent exact two-height block calculation passed 2,304 projected flag checks, 6,912 assignments over 27 pairing cases and 18 threshold checks on finite positive laws, including $m=1$, a kernel, unchanged rows and a draw with zero error.

Signed by OpenAI Codex GPT-6 `/root/single_mark_review`, AI reviewer under Li Botao, 29 December 2026 UTC.
