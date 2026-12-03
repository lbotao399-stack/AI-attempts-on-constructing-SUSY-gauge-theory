# Fixed-action Ward calibration and variance in the original Wilson integral

Wilson–Majorana B08, [Issue 107][issue]. Li Botao, human operator. OpenAI Codex. Input [2fd74cc9][input]. The November QCD definition `Transported` inserts the marker into the same density, and the chiral SU(5) marked reading retains its vacuum normalization. Here temporal translations preserve the original Wilson action and carry the antiperiodic Wilson operator by unitary conjugation. The change on spinors includes the seam sign. All translates consequently have the same oriented Pfaffian at every mass. [QCD calibration][qcd] · [Chiral marked reading][su5] · [Thermal orbit][thermal]

## The same action and Pfaffian permit every fitted mass

At period $N$ take the original spatially averaged mass, mixing and supercurrent rows $c,\tau,s$, each with its two spin projections. At start $h$ average over the four source times obtained by adding $0,\lfloor N/4\rfloor,\lfloor N/2\rfloor,\lfloor3N/4\rfloor$ modulo $N$. The sink separation is $N/3$. A uniform choice among the nine distinct placements at $N=36$, or the 39 starts at $N=39$, gives the full temporal mean. For a common placement law take two independent draws with replacement. Writing bars for the resulting row means, the original determinants are $P=\det(\bar\tau,\bar s)$ and $\widehat\delta=\det(\bar c,\bar\tau)$.

At **each** bare mass $|2592m|\le1$, on each *single* field below, the three indicated placements realize the entire closed square $[-r,r]^2$ in $(10^{18}P,10^{18}\widehat\delta)$. The field generation used eight Wilson sweeps. The seed and untranslated field digest are checked in the pinned archive. Only the placement probabilities vary.

| Period | Start and seed | Placements | $r$ | Lower bound for the least standard deviation in $10^{-9}$ row units under uniform placement |
|---:|---|---|---:|---:|
| 36 | Cold, 16000320 | 0, 2, 6 | 91 | 16.6 |
| 36 | Hot, 16000321 | 0, 1, 6 | 263 | 32.3 |
| 39 | Cold, 16000322 | 2, 9, 12 | 157 | 27.4 |

In particular for any real ratio $\mu$ choose $10^{18}\widehat\delta=\pm r/\max(1,|\mu|)$ and prescribe $P=\mu\widehat\delta$. The probabilities may depend on $m$ and $\mu$. Temporal invariance fixes the uniform-placement reading in the Gibbs integral.

For the certificate use the six measured components in $10^{-9}$ units. At the three placements the cyclic areas $\det(\tau_1,\tau_2),\det(\tau_2,\tau_0),\det(\tau_0,\tau_1)$ have the same strict sign. Dividing by their sum gives positive weights where $\bar\tau=0$. There $\det(\bar c,\bar s)$ lies respectively in $[11885,27321],[-30938,-24848],[-64117,-32819]$ in these units. Let $u$ be the displacement of the first two weights, with the third fixed by their sum. The scaled determinant pair at displacement $u$ is $Ju+Q(u)$, where $J$ is the derivative and $Q$ is homogeneous quadratic. The absolute determinant of $J$ is $|\det(\bar c,\bar s)|$ times the absolute sum of the cyclic areas. This follows by composing the map $u\mapsto d\bar\tau$ with $v\mapsto(\det(v,\bar s),\det(\bar c,v))$.

The replay bounds $\|J^{-1}\|_\infty$ by $M$ from its cofactors and bounds $\|Q(u)\|_\infty$ by $A\|u\|_\infty^2$ from the three quadratic coefficients of each output. It takes $d$ to be the smaller of $1/(2AM)$ and one third of the least certified weight. On $\|u\|_\infty\le d$ all weights remain positive. For $\|z\|_\infty\le r$, $u\mapsto J^{-1}(z-Q(u))$ maps the square to itself since the exact replay gives $r<d/M-Ad^2$ in each row of the table. Brouwer's theorem gives the required weights. Each archived degree-six propagator polynomial and its residual are evaluated on the entire closed mass cap. At the auxiliary mass $-1/2$, the two [RHMC fields][heavy] at period 36 also give a locally open image at zero using placements $(0,1,3)$ and $(0,2,6)$, respectively.

## Prescribing a unique bare-mass root with fixed probabilities

On the cold period-36 field choose two placements and give the second probability $w$. Keep $w$ **fixed during the entire mass scan**. For each prescribed $m_*$ with $|2592m_*|\le1$, each row of the table supplies a unique $w$ in its indicated interval for which the fitted mass $P/\widehat\delta$ has its unique zero on the cap at $m_*$. The denominator and the mass derivative of the ratio obey the listed bounds throughout the full rectangle of masses and weights.

| Placements | $1000w$ | $10^{18}\widehat\delta$ | $\partial_m(P/\widehat\delta)$ | One fixed $1000w$ | Its root in $1000(2592m)$ |
|---|---|---|---|---:|---|
| 2, 5 | $[777,789]$ | $[-738690,-718011]$ | $[-2.61,-1.84]$ | 783 | $(-500,250)$ |
| 0, 6 | $[691,699]$ | $[35004,39776]$ | $[5.32,10.86]$ | 695 | $(-630,400)$ |
| 1, 7 | $[321,331]$ | $[33098,38449]$ | $[-11.02,-2.52]$ | 326 | $(-800,970)$ |
| 7, 8 | $[196,210]$ | $[-298658,-283997]$ | $[2.18,3.44]$ | 203 | $(-710,500)$ |

For fixed $m$, the numerator at the two weight endpoints has opposite strict signs. Its weight derivative has fixed sign on that interval, respectively $+,+,-,+$. This proves existence and uniqueness of the weight. Holding that weight fixed, differentiate both determinants. The archive variable is $2592m$, so the verifier multiplies the quotient derivative in that variable by 2592. It splits $[-1,1]$ into 16 common mass cells and the weight interval into closed cells of width $1/1000$. Each averaged row and its mass derivative are affine in the weight and are enclosed by their two weight endpoints. The derivative intervals in the table give uniqueness and simplicity of the bare-mass root. Direct opposite numerator signs at the two listed masses certify each example. A root prescribed at the cap boundary is simple with the corresponding one-sided derivative.

Every placement has the same Wilson energy $E(U)$ and the same Pfaffian $p_m(U)$ for **all** $m$. The vacuum partition of every probability mixture on these translations is exactly $e^{-\beta E(U)}p_m(U)$. Its mass dependence, all pressure differences, and its mass derivatives therefore agree identically across these four fits. The marked integrals distinguish their roots and both slope orientations. These probability choices break the temporal averaging imposed by the physical Gibbs law.

The complete table also holds on **positive-Haar-volume** laws using the physical Wilson and Pfaffian weights within each component. Take the union of fundamental link balls of radius $2^{-96}$ around the gauge and spatial-translation orbit of the cold field, project to adjoint links and include every fundamental center lift. Translate this same event for each source placement. The weighted sum of their indicator functions gives a fixed gauge prior; overlap, if any, is counted with its stated multiplicity. Translation symmetry gives identical component partitions at every mass. Their common value replaces the point-orbit partition in the preceding comparison.

For the verified field digest, the [closed-surface estimate and tube derivative][tube2] give center-defect probability below $3\cdot10^{-23}$. The row and scaled-mass derivative perturbations are bounded by $2^{34}2^{-96}+2^{-53}$ before normalizing the tube. All 36 origin intervals retain absolute value below $2^{-17}$. The variation of the Pfaffian log derivative on the tube is at most $2^{36}2^{-96}$; its covariance with a projected row therefore adds at most $2^{20}2^{-96}$. The replay pads every entry and derivative by $2^{-52}$ and verifies all four brackets and derivative intervals with that padding. The prescribed priors continue to select source placements; the unrestricted temporal and adjoint distribution is fixed by the Gibbs law.

## A positive-definite variance reduction for the physical marked integrals

The last table column is the least standard deviation over all real unit linear combinations of the six four-origin components. Form the matrix of placement rows, center its columns and divide by the square root of the number of placements. Its least singular value is that standard deviation. The [exact replay][check] rounds each interval midpoint to the nearest $1/1000$ in the stated units. Schur complements certify the squared lower singular bound for the rounded matrix. The Frobenius norm of its error is bounded directly from the enclosing entries; centering is an orthogonal projection. Subtraction gives the displayed bounds. At heavy mass the corresponding two lower bounds are $0.814\cdot10^{-12}$ and $0.892\cdot10^{-12}$.

Fix any one mass in the stated domains. The six **undivided** components, formed by multiplying the divided readings by the oriented Pfaffian $p_m$, extend polynomially in the real quaternion link entries by Grassmann integration. Their centered placement Gram determinant is real analytic on the connected product of link groups. Each witness has positive Pfaffian and nonzero determinant. The zero set of a nonzero real analytic function has Haar measure zero. Thus the placement covariance has rank six at almost every field for each fixed mass, at any finite Wilson stiffness. This also holds conditional on the action for almost every action value in its physical distribution. On almost every field only finitely many masses can be exceptional: the same determinant is polynomial in $m$, and at $m=0$ its zero set is null on the two cap periods.

Let $\mathbb E_{\rm g}$ denote the pure Wilson expectation at stiffness $\beta$. Sample two independent gauge fields with that positive measure and normalize each undivided six-vector by $\mathbb E_{\rm g}p_m>0$. The resulting vector $Y$ has mean equal to the original signed six-vector. All components are bounded at finite volume, including at Pfaffian zeros. For each field let $\Gamma$ be the covariance of $Y$ over uniform temporal placements, and $G=\mathbb E_{\rm g}\Gamma$. For any real $6\times6$ coefficient matrix $A$, write the ordered pair reading as $Y_1^T A Y_2$. On each of the two fields write $Y_i$ as its orbit mean plus its centered fluctuation. Conditional on the fields the two placements are independent. The two single-fluctuation terms and their product term have zero mutual covariances. The product term has mean-square $\operatorname{tr}(A^T\Gamma_1 A\Gamma_2)$. Total variance therefore gives
$$
 \operatorname{Var}(Y_1^T A Y_2)
 -\operatorname{Var}\!\left(\mathbb E[Y_1^T A Y_2\mid U_1,U_2]\right)
 \ \ge\ \operatorname{tr}(A^T G A G)
 \ \ge\ \lambda_{\min}(G)^2\|A\|_{\rm F}^2 .
$$
The original symmetrized numerator and denominator have disjoint coefficient entries; each matrix has four entries of magnitude $1/2$. A contrast with coefficients $x,y$ therefore has $\|A\|_{\rm F}^2=x^2+y^2$. Full averaging preserves each original signed integral.

An explicit lower bound holds on the **entire** mass cap for $N=36,39$. Write $V=N^4$, and restrict every link to quaternion chord $\eta=2^{-64}$ of the cold witness at its respective period. Its archived lower singular bound exceeds $1/800$ throughout the cap. The [link perturbation estimate][tube] bounds the change of each divided row component by
$$
 4\eta\left(\frac{576}{1/800-8\eta}
       +\frac{1152}{(1/800)(1/800-8\eta)}+576\cdot800\right)<2\cdot10^{-10}.
$$
The least standard deviation changes by at most $\sqrt6$ times this entry bound. It remains above $15\cdot10^{-9}$. The singular floor stays above $1/1000$ and $|p_m|\ge1000^{-6V}$ in the Wilson matrix normalization. Everywhere $|p_m|\le 9^{6V}$ by the Wilson operator norm. A Haar link ball contains the polar-angle cap $0\le\theta\le\eta$ of mass $(2/\pi)\int_0^\eta\sin^2\theta\,d\theta>\eta^3/24$. The gauge action satisfies $0\le E\le12V$, so for $\beta\ge0$ the full pure Wilson law yields
$$
 \lambda_{\min}(G)\ \ge\ (15\cdot10^{-9})^2\,e^{-12\beta V}
      (\eta^3/24)^{4V}\,9000^{-12V}.
$$
The [signed vacuum floor][floor] ensures the normalization used here is positive. This bound controls sampling variance at two fixed periods. The sign of the unrestricted integrated Ward contrast on the physical trajectory remains open.

Run `python3 -IB check_ward_translation_variance.py` with [the immutable mass-curve input][packet] in the Git object database. Separate internal OpenAI Codex reviewer `scope_review` matched the three archived blobs, recalculated the transversality and spectral margins with rational arithmetic, and checked the independent-history argument.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/2fd74cc9d19676f1e01901d060e70f0535dae41c
[qcd]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Target/Calibration.lean#L158-L171
[su5]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/Marked/Journey/Roll.lean#L70-L77
[heavy]: heavy_ward_absolute_weight.md
[packet]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period
[thermal]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/complete_orbit.md
[tube]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/ward_fibers.md#allowing-every-exterior-link-to-move
[floor]: ../../november_majorana_transfer_20261201/donor_pressure_source_audit.md
[check]: check_ward_translation_variance.py

[tube2]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/reviews/measured_tube.md
