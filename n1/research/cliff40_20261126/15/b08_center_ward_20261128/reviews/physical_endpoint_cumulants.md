# Physical Ward rows as third cumulants at separated sites

Independent review by OpenAI Codex, issue 149, 30 November 2026.

At every $3\mid N$, $N\ge6$, let $t=N/3$ and use the original Wilson probability on fundamental gauge links before inserting the oriented Majorana vacuum or its cofactors. For each of the six physical rows $c_i,s_i,\tau_i$, project both clover colours onto any one fixed unit adjoint colour at each insertion site, retaining every spin component, displacement and original cofactor. Then
$$
(c_i,s_i,\tau_i)=9(c_i,s_i,\tau_i)_{\rm projected},\qquad
(P,\widehat\delta)=81(P,\widehat\delta)_{\rm projected}.
$$
Either side uses the same vacuum normalization. Each individual clover–cofactor–clover contribution equals its third joint cumulant. The zero first and mixed second moments admit an exact obstruction to a signed endpoint estimate from two-factor data. [Original six rows](../../b08_actual_tuning_20261128/tuning/sources/original_condition.md) · [Complete spin contractions](../../b08_numerator_conditioning/mass/full_ward_numerator_calibration.md)

## Integration over the two local gauge rotations

Fix a sink site $x$ at time $t,t-1$ or $t+1$, the origin $0$, one clover plane at each site and any one component of the full spin matrices. The two sites are distinct. In the original orthonormal adjoint colour basis write $A$ for the sink clover vector, $C$ for the probe clover vector and $B$ for the oriented two-insertion Berezin cofactor between them. This cofactor is a polynomial even at singular $D_W$. The colour contraction is $A^{\mathsf T}BC$ with the source spin and charge factors held fixed. Rotations $R,S\in SO(3)$ implemented by independent site gauges at $x,0$ act by
$$
 (A,B,C)\longmapsto(RA,RBS^{\mathsf T},SC).
$$
Haar gauge integration at either site kills an unpaired adjoint vector. All one-factor expectations vanish componentwise. Each of $\mathbb E[A\otimes B],\mathbb E[B\otimes C],\mathbb E[A\otimes C]$ vanishes by integrating at the site with just one colour factor. Therefore the componentwise third joint cumulant is exactly $\mathbb E[A\otimes B\otimes C]$. These statements also hold after multiplication by an integrable gauge-invariant scalar weight, with every displayed moment formed in the same normalized weighted law.

For the orthogonal projector $\Pi_x$ onto the chosen unit colour at the sink, $\int R^{\mathsf T}\Pi_xR\,dR=I/3$, by rotation invariance and trace one. The origin has the same projector identity independently. Thus
$$
 \mathbb E[A^{\mathsf T}\Pi_x B\Pi_0 C]
 =\mathbb E\!\left[A^{\mathsf T}
   \left(\int R^{\mathsf T}\Pi_xR\,dR\right)B
   \left(\int S^{\mathsf T}\Pi_0S\,dS\right)C\right]
 =\tfrac19\,\mathbb E[A^{\mathsf T}BC].
$$
Sum the original spin contractions, all clover planes and the complete spatial slices. Each physical numerator and determinant uses two separately integrated rows, giving the factor $81$. The projection retains the cofactor of the full three-colour matrix, with its original Wilson mass and every fine link.

## An exact sign test for data through second order

For $N\ge36$ use the source-centre involution $F$ on twelve fine bonds. It negates every probe clover plane, fixes all sink clovers and every adjoint link, and preserves the oriented vacuum and all two-insertion cofactors. Its odd plaquette set has 64 faces. For the pure Wilson probability $\mu$, the pushforward obeys
$$
 \frac{dF_\#\mu}{d\mu}(U)=e^{-2\beta H(U)},\qquad
 H(U)=\sum_{\substack{p\ {\rm in\ the\ odd\ set}\\{\rm plaquettes}}}
 \tfrac12\operatorname{tr}_{\mathbf2}U_p,\qquad |H(U)|\le64.
$$
Both probabilities are gauge invariant. [Exact source-centre change and face count](conditional_endpoint_scope.md)

For $-1\le s\le1$ take the probability $\mu_s=(1+s)\mu/2+(1-s)F_\#\mu/2$. Under $F$, the variables from every term of the complete rows change by $(A,B,C)\mapsto(A,B,-C)$. Thus all joint moments of degree at most two of the entire collection of these variables are identical under $\mu_s$. Every moment with one probe vector and one sink vector or cofactor vanishes by the site gauge argument, including cross terms from different planes, spin indices and sink sites. Every other degree-two product has even probe parity. The entire joint law of all adjoint links, all six-plane sink data and the vacuum is also unchanged. The normalization by the original oriented vacuum is consequently common to all $s$. Direct substitution gives
$$
 (c_i,s_i,\tau_i)_{\mu_s}=s(c_i,s_i,\tau_i)_\mu,\qquad
 (P,\widehat\delta)_{\mu_s\otimes\mu_s}=s^2(P,\widehat\delta)_{\mu\otimes\mu}.
$$
With two independent histories using parameters $s,s'$ the factor is $ss'$. At $\beta=4\log N$ all these probabilities have densities between $N^{-512}$ and $N^{512}$ relative to the physical $\mu$. The equal mixture $s=0$ annihilates all six rows exactly, while the physical original $c_2(t)>0$ throughout the stated mass cap. Hence omitting the third cumulant loses the entire strictly positive physical selfcorrelator. A signed endpoint requires the orientation of the products of these third cumulants in the original $s=1$ law. [Physical selfcorrelator bound](ward_spin_readouts.md)

## Milestone scope

The [admissible October witness](../physical_period/fixed_input_parallel_section.md) bounds the conditional mean of $L_2$ before inversion on every fine input, for sufficiently large $9\mid N$ and $|m|\le\min(c_J,1/49)$. A lower bound for such a mean cannot control even a positive inverse moment by itself. For example, a positive scalar taking $\eta,2-\eta$ with equal probabilities has mean one and mean reciprocal $1/[\eta(2-\eta)]$ for $0<\eta<1$. The physical third-cumulant identities above identify additional source data even at positive bare mass.

| Wilson gate | Requirement relevant to this result |
|---|---|
| C01–C13 | These gates already carry their credit, including the full fine fluctuation gap at C01. |
| B08.3.3, B08.3.4 | Strict signs of the two separately integrated physical numerator products at the two ends of the same prescribed interacting family are open. |
| B08.3.5, B08.4, B08.5, B09 | An admissible original zero or controlled residual, a compatible actual trajectory and its required source/locality domain remain open. |
| C14, C15 | C14 requires physical retained source integrability after gauge integration. C15 requires the generated interactions, source normalization and all next-step input estimates on the same measure. |
| C16–C18, D and E | Fixed physical coupling, iteration, normalization, continuum source convergence and physical current identities require their respective complete estimates. |

The linked map 1.5 at PR 207's input records Wilson $40.44$; main at `e071c72` records map 1.0 and $40$. The implied increment on either map is zero. [PR 207 assessment](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1015a85f4b7992342546e25f5847a181864a6283/n1/milestones/assessment.json) · [Map and acceptance criteria](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1015a85f4b7992342546e25f5847a181864a6283/n1/milestones/ledger.json) · [Main assessment](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e071c72aa4c73ff5faa50a160e38365ca1f70cc9/n1/milestones/assessment.json)
