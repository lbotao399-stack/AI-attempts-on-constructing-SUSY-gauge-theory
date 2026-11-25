# Independent bounded review: the bare W2 collar inverse

**Task:** cliff40-10, Wilson–Majorana, C15; relates to [#144](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/144), [#143](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/143), and [PR #156](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/156). This independent supplement does not change task ownership. Human operator: Shaoyang Guo. Calculation and packaging: OpenAI ChatGPT (Dot), with its research assistant. Separate acceptance review not yet performed; no Lean claim.

## Pins and scope

Base `8a3955f7e378c1e7779e4e9123f4a83a8ce63e84`. [W2 bare (M), norm and complex link perturbation](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/72cd7b4a952082f23555239bfa7ea9eef3b4bca4/n1/research/october_route_20261125/w2_fermion_block/determinant_rep/connected_far_determinant.md#L34-L101). [W5 marked chart and complete Hit price](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/99659dfc3f2bd752fd64dc763bc05c4aa2155a59/n1/research/cliff40_20261126/10/README.md#L66-L143). Real zero bare mass, identity adjoint link field, seam-free patches with no wrapping. Spin block retained, identity in color. These are certificates for the bare operator only, plus a conditional local perturbation calculation, not an interacting chart, a continuum limit, or milestone credit. No default test, dependency or score changes.

## Results

1. **The scalar expansion does not give absolute row contraction in the proposed norm.** At the center of a ratio-three cell, the row of `I−M/10800` has diagonal norm `1−(4+1/81)/10800`, eight merged Wilson/Gram blocks of norm `(80/81)/10800`, and 72 Gram-only blocks of norm `1/(81·10800)`. The exact sum is `97243/97200 > 1`; support weights ≥1 cannot repair it. This does not contradict the published operator-norm contraction.
2. **The nonoverlapping one-cell Dirichlet candidate also fails.** `dirichlet_residual.py` gives a certified lower bound on the center absolute column sum of `60315200723/50000000000 > 1.2`. Exact integer solve residual and the compressed accretivity gap make this lower bound independent of the floating solve's correctness.
3. **A one-cell halo passes two different bare tests.** Solve on a side-9 whole-cell patch for each input in its disjoint three-site-per-axis core, then extend by zero. Inside the patch the residual vanishes; on each outside face it is the corresponding Wilson boundary hop times the patch inverse column. The on-cell Gram has no term crossing this boundary. All 81 source residues, all four spin columns and every collar site are included. Outward integer certificate: maximum absolute column ≤0.756821188, row ≤1.1727875664, Schur operator bound <0.943 after taking absolute values of the blocks. The more detailed 81×81 residue fold certifies a **different norm**: positive integer weights give maximum weighted right ratio 0.705699 and left ratio 0.701112 at the center. The weight ratios telescope along walks but still affect endpoint constants.
4. **A small holomorphic marked neighborhood can be paid in this bare block norm.** At identity the compressed Hermitian Wilson kinetic term has gap `4(1−cos(π/10))>0.19` (the Gram is positive). For each link and inverse, static relative error ≤10⁻⁸ and combined increment from the two marks on their outer polydisc ≤2×10⁻⁹. The local resolvent identity, the W2 four-link Q bound, and the collar incidence count yield the entrywise majorant in `weighted_W2_dual.py`. At half the two outer radii, sum the positive total degree Cauchy bound with factor 3 on the marked **difference**, not on the baseline. The two resulting weighted ratios are ≤0.744781 and ≤0.755584 before support pricing. This is a local bare neighborhood with explicit, very small radii, not a full Healthy gauge domain.

For a nonnegative labeled operator majorant (A) with (Aw\le q_Rw) and (v^TA\le q_Lv^T), let (J_x) be the submajorant of transitions whose complete footprint contains (x). The bound
`vᵀ (Σₚ Aᵖ) Jₓ (Σᵣ Aʳ) w ≤ [1/((1−q_L)(1−q_R))] vᵀJₓw`
follows from the two geometric inequalities. Counting a path once per hit only enlarges this absolute bound. For the certified marked residual, the multiplier is <16.031. This is an interface; (J_x) itself has not been priced in the project's norm.

## Reproduce and review

Requires Python 3, NumPy and SciPy (tested with NumPy 2.3.5 and SciPy 1.17.0). From this directory:
```sh
OPENBLAS_NUM_THREADS=1 python3 dirichlet_residual.py
OPENBLAS_NUM_THREADS=1 python3 buffered_wilson_weighted.py --all --cert 1
OPENBLAS_NUM_THREADS=1 python3 weighted_W2_dual.py
```
The all-input collar pass uses CPU arithmetic and can take about a minute. Floating point proposes a rounded solve and the two vectors only. The certificate applies the exact 162-scaled Wilson/Gram stencil to the integer iterate and checks positive-vector inequalities using integer/rational arithmetic. Each projected collar matrix has rank at most two; the upper block norm uses the exact trace/discriminant of its Gram with outward integer square roots. The NPZ files are small recomputable certificate arrays, not measurement datasets. The replay log is retained separately.

## First unpaid estimate

Construct and price the full tagged first chart on the *actual* conditional law. Keep the original Schur mixed and contact terms, physical Pfaffian body, denominator, Q endpoint factors, and all gauge/anchor/source reads and forced sectors. W5 Eq. (17) also requires a **separate** support-weighted rooted sum and smallness margin. The residual inequality cannot substitute for it. Next: turn support labels into the prescribed cover and Healthy anchored price and compare on a nontrivial admitted gauge domain. The present evidence proves neither C15 nor any change to the ledger.
