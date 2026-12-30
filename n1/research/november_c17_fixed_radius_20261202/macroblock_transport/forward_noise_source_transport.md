# Actual forward gauge-noise integration of the complete macroblock source error

## Scope and sources

This extends the uniform deterministic source result in [macroblock_source_transport.md](macroblock_source_transport.md). That packet is frozen at recipient commit f58bb8492022d9c07403c394197209f084f2117a, PR #290. Operator: Li Botao. Author: ChatGPT GPT-6 Astra Pro, /root/rg_supplier. This extension concerns Issues #149/#151, original Wilson–Majorana sources and the actual tagged October gauge kernels used by the November program.

The following original source files were read at yang-mills-group/OpenAI-YM-20261028, commit 3456e5e75cf8d4cd558955a5c7638fba2d68f464:

- YM/RG/Block.lean, lines 36–74, 123–155 and 197–210: StepData.frames, connector, prediction, likelihood, noise, chosen, noise_mass and density_total.
- YM/RG/Patch.lean, lines 51–55, 114–131 and 148–180: Patch.radius, score, minimizing, selected, frame, bondCost, best, predict, frameMass and predictorMass.
- YM/Gauge/MatrixGroup.lean, lines 112–125, 143–158 and 187–194: Gauge.price, chord, chord_price, chord_triangle and probHaar.

The recipient's n1/research/october_route_20261125/w5_soul_step/conditional_measure/body_gauge/normalized_conditional_gauge_derivatives.md, at 3e6e980e15db69fdbd3c2ebe2d620229217efa3a, equation (3), gives this exact kernel in the original SU(2) convention. Its backward conditional law at fixed retained field is distinct from the forward law used here.

All intermediate gauge fields and physical site/bond tags are integrated with their actual normalized forward kernels. Assume the actual source's Branches hypothesis at each given step, as required by StepData.chosen and isKernel for measurability and tag normalization. The pointwise minimizing-frame estimate below does not require a further uniqueness or smoothness assumption. The initial fine field is fixed. The terminal gauge field is integrated in probability Haar for the final norm statement. No fixed-terminal posterior estimate is claimed.

## 1. The actual forward law and a normalized SU(2) noise tail

At step j, the original tagged kernel first chooses the physical tag t_j with likelihood summing to one at the incoming field, and then chooses outgoing links with density

\[
 \prod_e \frac{\exp[-a_j\,\mathrm{price}(U_{j,e}
               \mathrm{prediction}(U_{j-1},t_j)_e^{-1})]}
                    {Z(a_j)},
 \qquad
 a_j=\beta_j\,\mathrm{kernel}_j.\mathrm{penalty}>0 .
 \tag{1}
\]

Here price(g)=1-Re tr(g)/2 and Z(a)=int_SU(2) exp[-a price(g)] dg with probability Haar. Thus the original tag and gauge factors define a genuine forward probability law at fixed U_0. No physical fermion factor has been inserted in this conditional probability.

For SU(2), write the conjugacy angle as θ in [0,π]. Probability Haar has radial density (2/π)sin^2 θ, price=1-cos θ, and the defining-representation chord is 2sin(θ/2). For 0<=θ<=1, sin θ>=θ/2 and 1-cos θ<=θ^2/2. Integrating only 0<=θ<=(1+a)^(-1/2) gives

\[
 Z(a)\ge
 \frac{2}{\pi}e^{-1/2}
 \int_0^{(1+a)^{-1/2}}\frac{\theta^2}{4}\,d\theta
 =\frac{e^{-1/2}}{6\pi(1+a)^{3/2}}.
 \tag{2}
\]

Consequently every noise link, conditional on its past and the current physical tags, satisfies for 0<r<=2

\[
 {\mathbb P}\!\left[
 \mathrm{chord}\{U_{j,e}\mathrm{prediction}(U_{j-1},t_j)_e^{-1}\}>r
 \,\middle|\,\text{past},t_j\right]
 \le
 6\pi\sqrt e\,(1+a_j)^{3/2}e^{-a_jr^2/2}.
 \tag{3}
\]

Right Haar invariance removes the prediction without changing Z. This bound is uniform in every branch and every incoming configuration. Subsequent physical tags are not conditioned on when (3) is used.

## 2. A concrete all-tag predictor-to-straight bound

All plaquette and link chords in this section are in the defining representation. For SU(2) they equal the operator norm of the corresponding matrix difference. Adjoint operator differences are at most twice these chords: subtract the two conjugations and change their left and right unitary factors successively, retaining their action on the full Lie algebra.

Let R>=1 be an upper bound on the actual radius of every patch in the finite chain. For ratio-three steps the actual radius is 3(J+3), with J>=4. Put

\[
 n=(2R+1)^4,\qquad
 A=128R^2,\qquad
 M=5nA,\qquad
 D=2M+A=(10n+1)A,\qquad
 F=9+8D.
 \tag{4}
\]

These are explicit upper bounds, not free fit parameters. Assume the needed incoming fundamental plaquette chords are at most κ on the full patch footprint.

Choose one rooted axial frame h_0(x) given by an actual ordered path from the patch center to x. For every x,y in the patch and every coordinate order, the loop in via(h_0,U,x,y) has at most 16R unit edges. Stable sorting of its axes and cancellation of immediate backtracks uses at most (16R)^2/2=128R^2 orthogonal unit-square swaps. Each swap costs κ by unitary telescoping. The whole sorting lies in the coordinate box of the path. Therefore

\[
 \mathrm{chord}(\mathrm{via}(h_0,U,x,y))\le A\kappa,\qquad
 \mathrm{score}(U,h_0)\le\frac{A^2\kappa^2}{2}.
 \tag{5}
\]

On the minimizing branch the selected anchored frame h has no larger score. The score averages over at most n^2 pairs and 24 coordinate orders, since an actual patch radius can be smaller than R. Every individual nonnegative term therefore has price at most 24n^2 times the right side of (5). Take the pair (center,x), using h(center)=1. It follows that

\[
 \|h(x)-h_0(x)\|\le\sqrt{24}\,nA\kappa\le M\kappa .
 \tag{6}
\]

On the fallback branch, the actual normalized axial frame at an arbitrary tag differs from h_0 by a loop with at most 16R edges. It satisfies the stronger Aκ bound. Thus (6) holds for every physical tag of nonzero likelihood. This argument uses the actual minimizing property; it assumes no unstated smooth branch estimate.

The actual connector is h_x(z) times the length-three incoming transport at z times h_{x+e}(z)^(-1). Replacing the two frames by their rooted axial paths costs at most 2Mκ. The resulting path differs from the straight center-to-center predecessor product by a loop of length at most 8R+6<=16R. Its cost is at most Aκ, on the enlarged patch containing the two frames and the connector. Hence every connector lies within Dκ of that straight product.

If the predictor is a sampled connector, this already bounds it. On the best branch, its weighted bond cost is no greater than the cost at the straight product. The weighted triangle inequality and Cauchy–Schwarz give

\[
 \begin{aligned}
 \mathrm{chord}(\mathrm{best},\mathrm{straight})
 &\le \sum_z w_z\,
           \mathrm{chord}(\mathrm{best},Y_z)
       +\sum_z w_z\,\mathrm{chord}(Y_z,\mathrm{straight})\\
 &\le \left[\sum_z w_z
           \mathrm{chord}(\mathrm{best},Y_z)^2\right]^{1/2}
       +D\kappa
 \le 2D\kappa .
 \end{aligned}
 \tag{7}
\]

The source's nonnegative weights sum to one. Thus for every actual physical tag,

\[
 \boxed{
 \mathrm{chord}(\mathrm{prediction},\mathrm{straight})
       \le 2D\kappa .}
 \tag{8}
\]

No positivity of a fermionic conditional body is required in (5)–(8). The source's Branches hypotheses remain those of the existing actual kernel; no replacement frame, cutoff or tag law is introduced.

For the particular actual choice J=4 and ratio three,

\[
 R=21,\quad n=3418801,\quad A=56448,\quad
 D=1929844844928,\quad F=15438758759433.
 \tag{9}
\]

These constants are deliberately conservative. Equation (9) does not assert that the construction's current numerical parameters satisfy the resulting very small domain.

## 3. One explicit fine-curvature and genuine noise event

Fix b>=1, L=3^b and 0<ε<=1. Define the noise threshold by its explicit finite denominator,

\[
 r=
 \frac{\varepsilon}
 {2L^2+4\sum_{j=1}^{b-1}9^{b-j}F^j}.
 \tag{10}
\]

In particular 0<r<=1/18. Assume the original fine defining-representation plaquette chords are at most r on the footprint specified below. Require all relevant actual noise links at levels 1,...,b-1 to have defining-representation chord at most r from their actual predictions.

Let κ_j denote a bound for the defining plaquette chords whose vertices lie in the level-j box of radius H_j+1 specified below. From (8), every relevant outgoing fundamental link differs from its straight predecessor by at most r+2Dκ_{j-1}. Tiling a straight coarse plaquette by nine predecessor plaquettes gives

\[
 \kappa_j\le9\kappa_{j-1}+4(r+2D\kappa_{j-1})
          =F\kappa_{j-1}+4r.
 \tag{11}
\]

Starting from κ_0<=r and F>=9,

\[
 \kappa_j\le F^jr+
             4r\frac{F^j-1}{F-1}
          \le2F^jr.
 \tag{12}
\]

The actual adjoint mismatch η_j used in the frozen macroblock theorem therefore obeys

\[
 \eta_j\le2r+4D\kappa_{j-1}
          \le2r+8DF^{j-1}r
          \le F^jr.
 \tag{13}
\]

Also δ_0<=2κ_0<=2r. Equations (10), (13) now establish the frozen packet's exact hypothesis:

\[
 L^2\delta_0+
 4\sum_{j=1}^{b-1}9^{b-j}\eta_j
 \le r\left(2L^2+4\sum_{j=1}^{b-1}9^{b-j}F^j\right)
 =\varepsilon.
 \tag{14}
\]

Thus a good event defined by the actual forward noise supplies the complete deterministic source estimate. Intermediate links were not set to their predictors or replaced by straight fine links.

### Actual finite dependency footprint

Use lattice-cover coordinates centered at the specified final macrocell. For 0<=j<b, take

\[
 H_j=(R+4)(3^{b-j}-1),\qquad
 N_j=4(2H_j+3)^4\quad(1\le j<b).
 \tag{15}
\]

Define the level-j noise footprint to consist of all positive oriented edges whose origins have maximum-coordinate norm at most H_j+1; its count is at most N_j. Define κ_j on plaquettes whose vertices lie in that same box. The original final cell and every nested centered fermion cell lie inside these boxes. For a level-j edge in this footprint, its prediction reads the two physical patch frames and one length-three connector. In predecessor coordinates this requires at most radius 3H_j+R+7, including edge endpoints and one plaquette collar. The next larger box covers it because

\[
 H_{j-1}-3H_j=2(R+4)\ge R+7.
 \tag{16}
\]

Take the initial curvature hypothesis on all fundamental plaquettes with vertices in the box of radius H_0+2. The full recursion and its loop fillings then lie in the declared footprint. N_j is an upper bound on the number of distinct positive oriented noise links needed at level j; negative orientations use their inverses. On a periodic lattice repeated images can only reduce this count. Temporal spin signs do not enter the gauge noise and remain unchanged in the fermion source identity.

The event may conservatively require every noise link in these finite boxes to be good. The stochastic dependence of all tag choices is retained. Applying (3) successively at each step and using the union bound, rather than multiplying probabilities, gives

\[
 {\mathbb P}_{\rm forward}(\mathrm{bad}\mid U_0)
 \le
 \min\!\left\{1,
 \sum_{j=1}^{b-1}
 N_j\,6\pi\sqrt e\,(1+a_j)^{3/2}e^{-a_jr^2/2}
 \right\}.
 \tag{17}
\]

No total lattice volume enters this fixed-macrocell bound. The displayed dependence on b, the actual patch radius and the actual kernel stiffness is retained.

## 4. Actual integrated complete-source error

Retain the original source radii r_ξ,r_λ and the exact compensator C_X from the frozen packet. On the good event, its norm is bounded by

\[
 \|{\cal C}_X-1\|
 \le
 \exp\!\left[
 \frac{36}{5\sqrt L}r_\xi r_\lambda\varepsilon+
 \frac3{128}r_\xi^2\varepsilon^2
 \right]-1 .
 \tag{18}
\]

On every real compact history, without a curvature assumption,

\[
 \|A_H-A_D\|\le\frac2{\sqrt L},\qquad
 0\le c_*I-c_H\le\frac{L-3}{6L}I\le\frac16I.
\]

Thus the same complete exterior norm satisfies the global bound

\[
 \|{\cal C}_X-1\|
 \le
 \exp\!\left[\frac{24}{\sqrt L}r_\xi r_\lambda+r_\xi^2\right]-1.
 \tag{19}
\]

Combine (17)–(19) under the genuine normalized forward law:

\[
 \boxed{
 \begin{aligned}
 {\mathbb E}_{\rm forward}
       [\|{\cal C}_X-1\|\mid U_0]
 \le{}&
 \exp\!\left[
 \frac{36}{5\sqrt L}r_\xi r_\lambda\varepsilon+
 \frac3{128}r_\xi^2\varepsilon^2
 \right]-1\\
 &+\left\{\exp\!\left[
     \frac{24}{\sqrt L}r_\xi r_\lambda+r_\xi^2\right]-1\right\}
 \min\!\left\{1,
 \sum_{j=1}^{b-1}
 N_j\,6\pi\sqrt e(1+a_j)^{3/2}e^{-a_jr^2/2}
 \right\}.
 \end{aligned}}
 \tag{20}
\]

This is an actual conditional gauge integration, at fixed admissible U_0, of the full source compensator. It does not multiply the physical fine density into a supposed positive probability.

For each fixed b,R,ε and source radii, the second term tends to zero as every actual a_j tends to infinity. This follows directly because each a_j has only a fixed power multiplying exp(-a_jr^2/2), with r fixed by (10). No rate uniform in b along a prescribed interacting trajectory is inferred.

### Endpoint-Haar coefficient statement

The normed object here is the complete conditional kernel generating polynomial, with the original fine Grassmann field λ still retained. Retain the last gauge kernel and let the terminal field U_b vary. Its probability-Haar integral is one at every preceding history. The actual retained fermion source polynomial at fixed U_0 equals its direct comparison polynomial multiplied by C_X before the forward gauge integrals. The direct polynomial has mean A_D and contact c_*I and depends on U_0, not on the intermediate noise. Its norm is at most

\[
 \exp\!\left[
 \frac{12}{\sqrt L}r_\xi r_\lambda+6c_*r_\xi^2
 \right].
 \tag{21}
\]

The triangle inequality and (20) therefore bound the integral, over terminal probability Haar, of the complete coefficient-norm difference between the actual marked kernel output and the comparison marked kernel output by (21) times the right side of (20). Both outputs use the same full forward gauge law and its actual endpoint density, with λ still present.

Every original fine interaction and source polynomial may be multiplied before these operations. Its complete norm then appears as a factor at the fixed fine gauge field. If the full fine Berezin integral is subsequently taken, its coefficient-extraction norm must also be retained: with twelve fine Majorana coordinates per site and uniform fine row radius r_λ, the bound is r_λ^(-12V_fine) in the stated exterior norm, with the unchanged oriented charge normalization. This can be an extensive cost and is not a fresh current-volume density estimate. The exact coefficientwise identity nevertheless remains valid after that integral. If a further amplitude depends on the integrated intermediate history, its amplitude-weighted norm and tail must be retained; it does not inherit an unweighted bound for free.

The conditional expectation at a specified terminal gauge field would contain a terminal-density denominator and a posterior tilt. Equations (17) and (20) do not establish such a pointwise conditional statement.

## 5. Remaining physical supplier and verification scope

This extension pays the stochastic intermediate mismatch using the actual forward kernel, on the explicitly stated initial fine-field cap. It preserves every physical tag, source degree, contact, charge-conjugation matrix, Gaussian scalar and signed fine Pfaffian.

It does not estimate the signed fine-field integral outside the initial curvature cap, compare its norm with the actual signed partition, obtain a fresh current-volume pressure estimate, or prove a connected polymer norm on the common tuned trajectory. The initial curvature radius in (10) is very small; no assertion is made that its fine-law complement is negligible. A score award or full C14/C15/C17 completion would require those additional original obligations.

The analytic proof gives (2)–(21). The separate exact verifier checks the integer/rational constants, the deterministic geometry and event-budget arithmetic, the interpolation/source constants, and the complete preservation controls. It does not execute a physical multi-link Haar integral or a Lean build.
