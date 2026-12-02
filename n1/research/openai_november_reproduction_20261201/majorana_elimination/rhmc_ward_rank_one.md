# Exact loss of both calibration determinants on a restricted interacting law

Wilson–Majorana B08, [Issue 107][issue], input [4815a4bb][input]. Human operator Li Botao, calculation and distinct internal review by OpenAI Codex. The November massive-QCD [mass calibration][qcd] requires usable source readings on the chosen law. At period 36, stiffness $4\log 36$ and time separation 12, consider the two original spin projections of the mass, mixing-current and supercurrent columns $c,\tau,s$. In the normalized restriction of the original law the numerator is $P=\det(\tau,s)$ and the denominator is $\widehat\delta=\det(c,\tau)$. Both determinants use two independent histories. Their common conversion to unnormalized integrals multiplies by the square of the restricted partition.

For every prescribed $m\in[-1/2592,1/2592]$, there is an event of positive Haar measure on which the normalized $2\times3$ matrix with columns $c,\tau,s$ has rank exactly one. The event is invariant under gauge transformations, spatial translations and time translations by nine sites. It uses the original positive-Pfaffian sector at this mass. More generally one can prescribe both determinants throughout the following region:
$$
 |10^{18}(\widehat\delta-2P)|\le 20000,
 \qquad |10^{18}(\widehat\delta+4P)|\le 20000 .                         \tag{1}
$$
The events can all have the same positive unnormalized mass at the prescribed $m$.

## Three sectors of the physical law

Use trajectory 48 of lower-sea chain indices $0,2,4$; their seeds are 209969, 210481 and 210993. Around each field take the link-chord ball of radius $2^{-90}$ from the [mass-response estimate][curve]. Saturate under the indicated group of symmetries. The projected rows are gauge invariant and spatially averaged. The temporal translation acts on the antiperiodic spinor with the wrap sign; its signed permutation has determinant one after taking all twelve spin and color components. Thus the oriented Pfaffian is invariant. The spatial floor is greater than $1/100$ on each center and gives inverse norm at most 106 throughout the balls on the entire mass cap. Continuation from positive mass makes the signed density positive there.

The fixed-origin $c_1$ intervals at $m=-1/2592$ for all twelve shifted centers have pairwise distance greater than $61499\,10^{-12}$ after tube padding. Consequently the saturated sectors for the three chains are disjoint. The fixed-origin expectation on an invariant subset equals the mean over the four origins $0,9,18,27$. Its six components therefore obey the padded four-origin enclosures even after conditioning on any invariant subset within a sector.

At the prescribed mass integrate the original positive density $e^{-\beta E}p_m$ on these sectors. Choose $\epsilon>0$ smaller than each sector mass. For nonnegative probabilities $w_0,w_2,w_4$ summing to one, select the lowest Wilson-action values in sector $i$ up to measure $\epsilon w_i$. The nonconstant analytic Wilson action $E$ on the connected product of $SU(2)$ link groups has Haar-null level sets. Thus every required cut exists; use the empty set at zero. Cuts in each sector are nested, with symmetric-difference measure $\epsilon |w_i-w_i'|$. The union has mass $\epsilon$, and every normalized column is continuous in the weights because the source readings are bounded on the sectors.

## Two simultaneous determinant conditions

Set $x=w_0$, $y=w_4$, $w_2=1-x-y$, and vary $(x,y)$ in $[35/100,40/100]\times[42/100,435/1000]$. At each point expand either determinant as a quadratic in the three weights using the symmetrized determinant for each pair of sectors. The sector means may depend on the cuts. The [exact interval replay][check] bounds all six coefficients over 64 equal mass cells, including the center-to-ball error. For the two linear combinations the entire faces satisfy
$$
\begin{array}{c|r|r}
 & \text{lower} & \text{upper}\\ \hline
10^{18}(\widehat\delta-2P),\ x=35/100 &-41755&-25254\\
10^{18}(\widehat\delta-2P),\ x=40/100 &20780&37831\\
10^{18}(\widehat\delta+4P),\ y=42/100 &-49045&-23635\\
10^{18}(\widehat\delta+4P),\ y=435/1000 &28552&53568
\end{array}
$$
Indeed on a face with barycentric endpoints $u,v$ the three quadratic Bernstein coefficients of each bounding matrix $M$ are $u^TMu,u^TMv,v^TMv$. All weights are nonnegative. Subtract any target in (1). The first component has opposite strict signs on the two vertical faces and the second has opposite strict signs on the horizontal faces. The Poincaré–Miranda theorem gives a common zero. Equivalently, project the map that subtracts this continuous residual from $(x,y)$ back onto the rectangle. Brouwer gives a fixed point. The strict inward signs exclude every boundary face at a fixed point, so both components vanish.

For the zero target the same replay gives $\tau_1+\tau_2<-1/5000000$ for each admissible sector mean. Its convex mean is nonzero. Vanishing of both determinants forces $c,s$ into the line spanned by $\tau$. For any prescribed real number $r$, taking $\widehat\delta=10^{-14}/(1+4|r|)$ and $P=r\widehat\delta$ satisfies (1), so the same family of invariant restrictions realizes every finite Ward ratio. The conclusion for the original unrestricted unit spectator still requires the contribution of the complementary gauge fields.

The replay uses the [extra field receipt][extra] and two fields from the [earlier receipt][earlier]. It verifies 72 lower-endpoint projection intersections, the massless floors, hashes and comparisons on each full mass cell. Its Jacobian bounds apply to mixtures with fixed normalized component laws. The variable energy cuts above use only the face bounds. OpenAI Codex reviewer `scope_review` supplied the three-sector certificate and invariant cut construction.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/4815a4bbfa5fa6b26557868588a5252b7536d3f7
[qcd]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Target/Calibration.lean#L158-L171
[curve]: rhmc_ward_valence_curve.md
[check]: check_rhmc_ward_rank_one.py
[extra]: rhmc_ward_rank_one_field.json.xz
[earlier]: rhmc_ward_valence_curve.json.xz
