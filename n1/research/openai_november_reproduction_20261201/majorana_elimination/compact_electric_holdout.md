# A third Ward reading can vanish while the fourth remains incompatible

At $N=48$, take either original bare mass $m=\pm1/2592$, stiffness $4\log48$ and temporal separation $16$. Keep the temporal antiperiodic seam, spatial periodicity and the complete clovers. On explicit families of gauge- and translation-invariant open events in the region of positive Pfaffian, the full-spectator fit can satisfy the second electric projection exactly while the first electric projection has nonzero residual. The two electric residuals can also become arbitrarily large with the same sign in either direction. These are statements about the original signed law conditioned on those events. The unrestricted physical test of [PR 298][choice] is open.

Use the two full gluino–glue traces as rows 1 and 2 and append either electric trace. In each row $c,\tau,s$ denote the original mass insertion, mixing-current difference and supercurrent difference. Write $\delta=\det(c,\tau)$ on the two full rows. For either electric row $j$ denote the corresponding three-row determinant with columns $c,\tau,s$ by $\det(c,\tau,s)_j$. Where $\delta\ne0$ the fitted residual is $\det(c,\tau,s)_j/\delta$. For arbitrary real mass and mixing coefficients, adding their multiples of the first two columns to the last preserves both three-row determinants.

**Exact finite comparison.** The [archived data and adjoint reversal][orbit] give both complete time orbits of the two period-48 Wilson fields, including all four ordered electric and magnetic plane pairs. Take a convex mixture with weight $w$ on the hot-start orbit and $1-w$ on the cold-start orbit, and average the rows before taking determinants. To reconstruct an electric spectator restrict the source plane to electric in the original two-spin sums. The mass row uses both sink planes. The mixing row uses the centered electric sink difference and the supercurrent row uses the centered magnetic minus electric sink differences. The original complete rows are recovered on summing both spectator components.

These readings are real. In the worker's Euclidean frame precisely $\gamma_1,\gamma_3$ have imaginary entries. Conjugation followed by $\gamma_1\gamma_3$ commutes with all four gamma matrices, both temporal spin projectors and every real adjoint hop, clover color and boundary sign. It thus commutes with the invertible Wilson matrix and each ordered projected trace has its own complex conjugate as trace. The spatial gap certificate on both fields exceeds $1/2592$; continuity from positive mass fixes the Pfaffian orientation at both endpoints.

The following strict rational bounds hold at each mass. Electric trace 1 uses the identity projection and trace 2 uses temporal gamma, in the same convention as the full fit.

| Hot weight | Certified inequality |
|---|---|
| $[15/100,17/100]$ | $10^{19}\delta>4800$, $10^{29}\det(c,\tau,s)_1>490000$ |
| $15/100$, $17/100$ | $10^{29}\det(c,\tau,s)_2<-40000$, respectively $>65000$ |
| $19/100$, $20/100$ | $10^{19}\delta>1100$, respectively $<-780$ |
| $[19/100,20/100]$ | $10^{29}\det(c,\tau,s)_1>20000$, $10^{29}\det(c,\tau,s)_2>150000$ |

On the first interval continuity gives exact compatibility of electric trace 2 and strict incompatibility of electric trace 1 at the same fit. On the second interval the numerators stay positive while $\delta$ takes both signs and approaches zero from each side.

For all $0\le w\le1$ and every choice of mass and mixing coefficients, at least one of the **four** residuals has absolute value greater than $1900/10^{12}$ in the original lattice units. Expand each three-row determinant along the residual column. Its absolute value is bounded by the largest of the four absolute residuals times the sum of the three absolute minors of $c,\tau$ in that determinant. The [exact replay][check] divides $[0,1]$ into 2,000 equal cells. On each cell it takes the larger certified lower bound on the absolute three-row determinants and divides by the larger upper bound on the two sums of minors. The minimum over cells is greater than $1960/10^{12}$ at negative mass and $2158/10^{12}$ at positive mass. The weaker common bound retains a strict margin for conditioning.

**Unweighted events in the signed integral.** At each mass take disjoint small open metric tubes about the two compact orbits under local gauge transformations and all lattice translations. The positive gap persists on both tubes. Product Haar times the continuous oriented density is strictly positive there. The mass of a tube is continuous and strictly increasing from zero for sufficiently small radius: positive distance levels have zero Haar measure by the unit-gradient property of distance where differentiable, and each open annulus in this range has positive Haar measure. The orbit itself has measure zero by dimension. Use a group-invariant product metric.

For fixed sufficiently small total unnormalized mass, set the two tube masses to its fractions $1-w,w$ using their radii. At an endpoint omit the tube of mass zero. Conditional rows on their union are continuous in $w$. By invariance of each tube, replace the rows by their gauge and translation averages inside each integral. These averages converge uniformly to the corresponding orbit rows as the largest radius decreases. The determinants and their cofactors are polynomials in the rows. The strict margins in the table and in the cell bounds therefore persist uniformly on this family. The two intermediate-value conclusions and the common four-row residual floor follow. The events may depend on the chosen bare mass.

## A common positive polynomial spectator in the original signed integral

The four-row obstruction can be tested at both masses using the **same** bounded polynomial of the original links. For either of the two archived fields $V$, let $K$ be the compact group of local gauge transformations and lattice translations, with normalized Haar measure. For a positive integer $\ell$ take the spectator
$$
 \int_K\prod_{e\;\mathrm{positive\ links}}
 \left(\frac{1+\operatorname{tr}_{\mathbf2}(U_e(kV)_e^{-1})/2}{2}\right)^\ell dk .
$$
It is invariant, bounded by one and polynomial of degree at most $\ell$ in the real quaternion coordinates of each link. It is strictly positive at every configuration $U$. For a fixed translation, vanishing of one factor prescribes the gauge variable at its tail after fixing the independent variable at its head. This has Haar measure zero. At period 48 each of the finitely many links has distinct endpoints.

For a single Haar link, the variable inside the parentheses has the beta distribution with parameters $3/2,3/2$. This follows from the first-coordinate density $2\sqrt{1-t^2}/\pi$ of the unit three-sphere by putting $t=2x-1$. The Haar integral of the single-link factor and the mean squared Euclidean quaternion chord after tilting by that factor are respectively
$$
 \frac{(3/2)_\ell}{(3)_\ell}
 =\frac{(2\ell+2)!}{4^\ell(\ell+1)!(\ell+2)!},
 \qquad 4\,\frac{3/2}{\ell+3}=\frac{6}{\ell+3},
$$
where $(z)_\ell$ is the rising factorial. The full Haar mass is the single-link value to the power $4N^4$. After division by this mass, integrating any Lipschitz function against the spectator approximates its $K$-orbit average with error at most its Lipschitz constant times $\sqrt{24N^4/(\ell+3)}$. Condition on $k$, add the mean squared chords of the links, and apply Cauchy–Schwarz for their Euclidean product distance.

Apply this estimate to the Wilson weight times the oriented Pfaffian and to the Wilson weight times each original two-gluino complementary minor contracted with the two clovers. These unnormalized functions are smooth on the compact product, including fields where the Wilson matrix is singular. Each of the two limiting orbit vacuum readings is strictly positive at both masses. The normalized marked rows therefore converge to the corresponding certified orbit rows. One finite $\ell$ suffices for both fields and both endpoints.

Take any convex combination $p$ of the two polynomial spectators at this common degree. Its signed marked vacuum $\langle p\rangle_m$ is strictly positive at either mass. The row divided by that vacuum is a convex mixture of the two normalized polynomial-marked rows, with each coefficient proportional to its own marked vacuum. Every mixture weight is attained at each fixed endpoint as the polynomial coefficients vary. A common polynomial need not induce the same weight at the two masses. Uniform continuity of the finitely many cofactors on the compact weight interval preserves the strict four-row lower bound. In the original, **unrestricted** signed expectation, for all mass and current fit coefficients the largest of the four absolute linear residuals with $p$ inserted exceeds
$$
 \frac{1900}{10^{12}}\,\langle p\rangle_m .
$$
This applies in particular with the cold-field polynomial alone at both endpoints. Transferring the minor bounds before forming the residual makes the estimate uniform in the two unbounded fit coefficients. At each mass separately, varying the convex combination also gives the exact second-electric zero and the divergences from the table. The polynomial can involve every link. A Ward identity varied with this spectator must include its own supersymmetry variation and contact terms. The result bounds the specified four separated-current readings with a gauge mark inserted; the unit-spectator continuum Ward estimate remains open.

Human operator Li Botao, OpenAI Codex calculation, independent internal OpenAI Codex review by `scope_review`. Run `python3 -IB check_compact_electric_holdout.py` from a checkout containing the [archived commit][orbit]. An exported copy of the three pinned inputs can instead be supplied with `--source-dir`. The script verifies all three SHA-256 digests before loading the two-field replay. [Issue 107][issue] · [Ordered positive-mass control][ordered]

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[choice]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/da0ead08234b8f578e3e30633c6e1494155cb23e/docs/november-research-choice.md
[orbit]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/7b4b52cf6309354e63489009bdc02486cfc42303/n1/research/october_ym_majorana_20261124/wilson/averaged_gap
[check]: check_compact_electric_holdout.py
[ordered]: ordered_electric_holdout.md
