# Matched Ward slopes at three bare masses on eight parent fields

Wilson–Majorana B08, [issue 107][issue]. Human operator Li Botao. OpenAI Codex, input 9a0c7e71. At $N=36$, stiffness $\beta=4\log 36$ and separation $12$, use the original two full clover traces of the mass, mixing-current and supercurrent columns $c,\tau,s$. The [November calibration][qcd] transports the inserted density, and the [chiral marked reading][chiral] uses its own vacuum. To test mass response, the sea and valence masses take the same value on each run.

Start two runs from each of the eight [parent fields][starts], using identical proposal seeds within each pair. The bare endpoints are $-1/2592$ and $+1/2592$. Each batch has seven RHMC trajectories, followed by measurements at temporal origins $j,j+9,j+18,j+27$ for zero-based batch number $j$. The field filename records the opposite sign to the action's bare mass. The [endpoint archive][ends] supplies the configuration digests, solver enclosures, scheduler receipts and generating scripts. Nine jobs returned all four batches, and seven hit the worker timeout after returning usable batches. There are 55 distinct checkpoint digests and 383 accepted proposals out of 385 across their completed batches. Every returned checkpoint has a spatial kinetic floor exceeding $1/100$, which fixes its Pfaffian orientation throughout this mass cap by continuation.

At each endpoint first average over the indicated origins and over batches within a chain. For each **ordered pair of distinct chains**, form the determinant of the left mixing column with the right supercurrent column and separately that of the left mass column with the right mixing column. The measured Ward mass is the ratio of these two averaged determinants. All chains used for a prefix must reach it at both masses. The endpoint secant divides the difference of the measured Ward masses by $2/2592$.

| Batches per chain | Common chains | Accepted at each endpoint | Distinct-chain secant |
|---:|---|---:|---:|
| 1 | 0 through 7 | 55/56 | [0.6644, 0.6995] |
| 2 | 0 through 7 | 111/112 | [0.7921, 0.8292] |
| 3 | 0, 1, 2, 3, 5, 7 | 125/126 | [0.8578, 0.8790] |
| 4 | 5, 7 | 56/56 | [0.8645, 0.8802] |

The full, electric and magnetic projections are reconstructed from the certified ordered plane contractions before fitting. At the first prefix the six-row minimax residual multiplied by $10^{12}$ lies in $[56681,56907]$ at the lower mass and $[56003,56216]$ at the upper mass. These are errors after refitting both coefficients on the six specified rows in the [original minimax convention][fit].

## The source origin changes the sign on these same checkpoints

Use the first checkpoint on all eight chains. The single-origin endpoint secants at source times $0,9,18,27$ lie respectively in
$$
 [0.91198,0.92430],\quad [-3.04886,-2.52387],\quad
 [0.36340,0.37811],\quad [0.82858,0.83826].
$$
To enclose each ratio intersect the direct clover trace boxes with the plane-summed boxes. The numerator and denominator are affine in any one individual coordinate since the two chains are distinct. The denominator interval excludes zero. On the coordinate box the sign of the quotient derivative equals the sign of the denominator times the numerator derivative minus the numerator times the denominator derivative. Fix a coordinate at its minimizing or maximizing endpoint whenever this sign is certified. Enumerate both endpoints for each remaining coordinate. Separate affine dependence and the fixed denominator sign ensure both extrema occur at such corners.

In the original signed integral, [translation and the antiperiodic spin lift][trans] leave each integrated row invariant. The exact signed endpoint secant, whenever both Ward quotients exist, has a single value at all four origins. The maximum distance between that value and these four sample secants is therefore at least
$$
                         \frac{0.91198+2.52387}{2}=\frac{68717}{40000}.
$$
This lower bound is deterministic. The intervals enclose solver and aggregation error on the returned fields. Estimating the equilibrium secant requires control of the gauge sampling.

For each probability distribution on the four origins, use the same weights at the two masses and in both factors of the determinants. Along every line segment from the face assigning zero weight to time 9 to the vertex assigning it unit weight, the sampled endpoint secant has exactly one zero. Its weight on time 9 lies between $6345567/10^7$ and $9590713/10^7$. Indeed each mean determinant is quadratic in the weights, and each denominator has negative symmetrized coefficients. The numerator of the difference of quotients after cross multiplication has degree four. Group its Bernstein coefficients by the number of time-9 entries. The first two groups are positive and the last two negative. On the interior of any segment, divide the Bernstein polynomial by the positive fourth power of one minus the weight. It becomes a polynomial in the odds, with exactly one sign change, and opposite signs at zero and infinity. Bounding each group by its coefficient extrema and isolating the unique positive root gives the stated interval.

## Splitting the response at zero mass

For each of the eight parents repeat its first seven proposals with the same seed at zero sea mass and zero valence mass. All eight jobs completed. The first four jobs used a recompiled Ward solver with the exact interval argument $[0,0]$ for the mass; the last four compiled that correction before starting. The [zero-mass archive](ward_rotating_zero36.json.xz) includes the four resubstituted binary hashes and all eight raw records. Each zero-mass field and its two matched endpoint descendants have the same parent. The three descendants may differ.

For all eight chains, divide each one-sided difference of measured Ward masses by $1/2592$.

| Source time | Lower mass to zero | Zero to upper mass |
|---|---:|---:|
| Equal weights at 0, 9, 18, 27 | [0.67074, 0.69266] | [0.67155, 0.69293] |
| 0 | [0.90565, 0.93056] | [0.90610, 0.93026] |
| 9 | [−3.31002, −2.25418] | [−3.30500, −2.27627] |
| 18 | [0.35544, 0.38505] | [0.35674, 0.38580] |
| 27 | [0.82345, 0.84310] | [0.82403, 0.84310] |

At equal weights the measured zero-mass value minus the mean of the two endpoint values lies in $[-4278,4071]\,10^{-9}$. At time 9, retaining only the first four parents gives $[0.69515,0.73902]$ and $[0.69512,0.73789]$ for the same successive slopes. Adding the other four parents reverses both signs. The Bernstein calculation above applies separately to the two consecutive mass intervals. On every ray to time 9, each one-sided slope has exactly one zero; its time-9 weight lies in $[5913949,9676293]/10^7$ for the lower half and $[5937505,9671642]/10^7$ for the upper half.

Internal OpenAI Codex reviewer scope_review independently checked the endpoint archive against the raw lines, all returned field digests, and the first four zero-mass records. Run both replay scripts with assertions enabled for the full eight-parent calculation.

[Endpoint replay](check_ward_rotating_endpoints.py) · [Three-mass and corner replay](check_ward_rotating_zero.py)

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[qcd]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Target/Calibration.lean#L158-L171
[chiral]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/Marked/Journey/Roll.lean#L70-L77
[starts]: rhmc_ward_continued_fields.md
[ends]: ward_rotating_endpoints36.json.xz
[fit]: ordered_electric_holdout.md
[trans]: ward_translation_variance.md
