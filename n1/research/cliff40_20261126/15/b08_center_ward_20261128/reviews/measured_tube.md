# An open adjoint event for the measured period-36 Ward crossing

Independent reviewer OpenAI Codex, scope_review, 29 November 2026. Wilson–Majorana B08.3, issue 149. Write $x=2592m$ for the scaled bare mass and take $-1\le x\le1$. Use the period-36 cold exterior, seed 16000320 and eight sweeps, with untranslated SHA-256 `3b442a6acc75fe6fa95a206c67e683ca883ae673372d924cff67467979a6ee98`. The four temporal origins are $1,3,20,22$. [Mass records](../physical_period/four_origins.xz) · [Center and field identity](../physical_period/center_field36.txt) · [Exact replay](../physical_period/replay_center_root.py)

**Event and point probe.** Set $r=2^{-76}$. Around each of the four temporal translates take the union of the open fundamental per-link chord balls of radius $r$ about all its vertex gauge transforms and spatial translations. Project this union to the adjoint space, then take its entire inverse image in the fundamental link space. Denote these four events by $A_s$, where $s$ is the recorded origin. Individual signs on every fundamental link are free. Each event has positive product Haar measure because it contains a nonempty open product ball. Below we verify that the four events are disjoint.

The vacuum action and original oriented Pfaffian are invariant under translations and gauge transformations, including a translated antiperiodic seam implemented by the signed spinor translation. On the four events the Pfaffian is strictly positive throughout the cap by the [spatial gap](../physical_period/spatial_gap.md) and the operator perturbation bound below. Each $A_s$ is an exact temporal translate of the same event, so the four component integrals of the vacuum agree **at each mass**. Spatial invariance of each event gives the exact equality between the original fixed spatial point-source mean and the spatially averaged source mean. Indeed one may translate the integration variable through every spatial origin; the sink already sums the whole slice, and the source average is divided by $36^3$. This step also holds for a marked mean with the spatially invariant Pfaffian score. The four component means thus enter with weights $1/4$ under the physical conditional law on their union. The Ward determinant and numerator use two independent conditional draws and products of these means.

**Perturbation and all center lifts.** For any field in a component, choose a matching reference gauge and spatial translate, with a representative within $r$ on every fundamental link. The unshifted reference has real part of the Wilson matrix strictly above $1/800$ throughout the cap. Each axis has two orthogonal temporal or spatial spin projections, so the directional hopping perturbation has norm at most $2r$ by telescoping the two factors in adjoint conjugation. All directions cost at most $8r$. Thus $\|G_*\|<800$, $\|G\|<1600$ and $\|G-G_*\|\le8(1600)(800)r$ for the reference and perturbed inverses. The same bounds hold upon multiplying corresponding fundamental links by the same arbitrary center signs: adjoint transports agree. Accretivity and continuation to large positive mass preserve the original orientation.

For the spatially averaged source, its four spin columns have norm at most $12\,36^{-3/2}$ each and variation at most $48r\,36^{-3/2}$. Each summed sink has the bounds $12\,36^{3/2}$ and $48r\,36^{3/2}$ by the four-leaf clover and its six planes. In comparing corresponding signed lifts, the matched leaf vectors receive identical center signs. Write $X$ for any one of the six spatially averaged projected rows. The centered difference has total absolute weight one. At the representative with all relative plaquette signs positive,

$$
 |X-X_*|\le4[576(1600+800)+144\cdot8(1600)(800)]r<2^{34}r.
$$

The $x$ derivative uses $-G^2/2592$. The corresponding bound is

$$
 |\partial_x X-\partial_x X_*|\le
 \frac{4r}{2592}[576(1600^2+800^2)+144\cdot8(1600)(800)(1600+800)]
 <2^{34}r.
$$

The original cube-pair half-trace floor is the dyadic number `0x1.0c5be56d884a2p-1`, which exceeds $131/250+1/10000$. Each half trace changes by at most $4r$ and hence so does the minimum of the distinct two-face averages on each cube. By the [closed surface count](center_surface_price.md), the Wilson conditional probability of any nonflat relative center plaquette is bounded by
$$
 p=\frac{y}{1-y},\qquad y=\frac{6\cdot36^4}{80}\frac{(24/10^6)^6}{1-24/10^6},\qquad p<3/10^{23}.
$$
Center probabilities on a fixed adjoint field are independent of $x$. Flat choices preserve every clover and the Dirac matrix. On all lifts the absolute row bounds are $576(1600)$ and $576(1600)^2/2592$ for $X$ and $\partial_x X$. Integrating the complete center fiber therefore adds less than $2^{-53}$ to either row error in comparison with the reference representative. All these row and derivative comparisons are uniform in mass.

**Normalization derivative.** At each adjoint configuration the only mass dependence of its vacuum marginal is the original Pfaffian. Its log derivative with respect to $x$ is $S=\operatorname{Tr}G/(2\cdot2592)$. The four reference origins have the same value $S_*$. By the full dimension $12\cdot36^4$,
$$
 |S-S_*|\le\frac{6\cdot36^4}{2592}\,8(1600)(800)r<2^{36}r .
$$
The six reference row intervals, evaluated on $[-1,1]$ by [the mass polynomial](../physical_period/replay_mass_curve.py), all lie inside $[-4/10^6,4/10^6]$ on each of the four recorded fields. Thus each center-averaged row on the tube has norm below $2^{-17}$. Differentiating its normalized physical mean adds the covariance with $S$. Subtract $S_*$ inside the covariance, giving an absolute bound $2\cdot2^{-17}2^{36}r=2^{20}r$. The finite-dimensional integrations have bounded integrands and bounded derivatives on this cap, so differentiation under the integral applies. Combining the pointwise and covariance bounds, the difference from each orbit row and the difference from its $x$ derivative are both below $2^{34}r+2^{-53}+2^{20}r<2^{-40}$.

To check disjointness, at $x=0$ the unflipped first $c$ row multiplied by $10^6$ belongs respectively to $(-1.51,-1.50)$, $(0.24,0.25)$, $(-1.31,-1.30)$ and $(-2.79,-2.78)$. These open intervals have pairwise gaps greater than $1/10$. The spatially averaged and center-integrated row is defined on the projected field itself and is invariant under spatial translations and gauge transformations. The pointwise $2^{-40}$ bound thus excludes any common field from two different $A_s$.

**Rational check.** Take the four CRC/digest-checked records and evaluate their componentwise average by the same interval Horner recurrence as the exact replay. Add $[-2^{-40},2^{-40}]$ to each value and each $x$ derivative of a row. In the scaled mass cells $[-1+i/16,-1+(i+1)/16]$, $0\le i<32$, multiply the enlarged intervals in the original order. This gives
$$
 c_1\tau_2-c_2\tau_1>79/10^{14},\qquad
 \partial_x(s_2\tau_1-s_1\tau_2)>5/10^{16}.
$$
At $x=23/50$ the upper numerator endpoint is less than $-3/10^{18}$; at $x=33/50$ the lower endpoint exceeds $4/10^{18}$. These assertions also passed with the original center-probability row errors added again. Hence the original Ward ratio under the conditional physical law on $\bigcup_s A_s$ has a unique simple zero with $23/50<2592m_{\rm root}<33/50$. Each adjoint link now ranges over an open set and all fundamental center lifts are integrated at their physical weights.

**A full temporal bond.** On the same spatial exterior the vacuum remains positive under *every* replacement of any chosen temporal bond by the spatial gap, including its open spatial thickening. For the anchor exterior throughout this unrestricted bond write $G_V$ for the inverse with replacement $V$ and $G_*$ for the anchor inverse. Both have norm below 800. A difference of two three-dimensional rotations has rank at most two. There are two forward and two backward spin blocks, whence $\operatorname{rank}(G_V-G_*)\le8$ by the resolvent identity, and $\|G_V-G_*\|\le1600$. Therefore
$$
 |\partial_x\log\operatorname{Pf}(CD_V)
       -\partial_x\log\operatorname{Pf}(CD_*)|
 \le\frac{8(1600)}{2\cdot2592}<5/2 .
$$
For an open spatial thickening the same $800$ bound persists for sufficiently small radius by the strict dyadic gap margin at the anchor. In particular $5/2$ is a bound on the oscillation of the score between *any two* values of that bond on the fixed exterior. All center choices share this score.

Translate a *single marked original bond* with the entire field when forming the four components. After spatially averaging the source and pulling each translate back, their common vacuum factor is exact even when the marked link is integrated. Let $X(V,x)$ now denote the four-translation mean of a spatial row after complete Wilson center integration at a prescribed adjoint replacement. If its value and derivative each stay within $2^{-44}$ of their respective center-averaged anchor values for every replacement, the integrated value changes by at most $2^{-44}$ and its derivative by at most $6\cdot2^{-44}$. Indeed subtract the anchor row and score in the normalization covariance and use $2(5/2)2^{-44}$. The numerical replay above then certifies a crossing with the full bond. This sufficient condition also has an integral version: the same proof uses the respective conditional expectations of the absolute value and derivative changes.

For this measured crossing, the archived all-bond responses cover temporal origins $0,12$ at period 36 and only at the two mass endpoints. The four authenticated mass-curve records contain the original six readouts and their residuals across the cap. They do not bound the compressed source and sink responses at the translated marked bond or the resulting integrated errors above. The cap-wide coarse norm bound $576(800)$ exceeds the required variation tolerance. Thus the proof of the crossing integrates center lifts everywhere and adjoint perturbations of positive volume; the complete adjoint temporal-bond Ward crossing and the unrestricted ensemble remain open.
