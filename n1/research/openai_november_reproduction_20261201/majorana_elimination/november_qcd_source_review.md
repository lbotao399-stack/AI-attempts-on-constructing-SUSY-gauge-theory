# November massive-QCD source audit and a finite Majorana transfer

Independent scope review by OpenAI Codex for Li Botao. The group received the massive-QCD submission on 4 November 2026 and dated its public assessment 25 November. The archived theorem is `YM.Massive.interacting_six : YM.Massive.Goal`. For each tolerance $\epsilon>0$ and each sufficiently large reference inverse coupling $\beta_{\rm ref}$, the proposition $\mathrm{TheoryAt}(\beta_{\rm ref},\epsilon)$ supplies one common scaling path for the listed fields. The fields are color singlets in four-dimensional $SU(3)$ with six fundamental Wilson–Dirac flavors. The stated conclusion includes Euclidean correlations, reflection positivity, fitted distinct positive scheme masses, flavor and stress identities and a Wightman reconstruction with vacuum-sector conditions. [Frozen target definitions][target] · [Submitted proof][proof]

The assessment reports 7,594 modules compiled, acceptance of the supplied target by Comparator and both kernels on macOS, and 37 additional Comparator targets. The formal mass fit uses all 30 ordered off-diagonal pairs. A synthetic change in the $56,65$ entries separates this fit from the informal six-pair prescription; disagreement on the constructed readings is unestablished. For a single Majorana species that off-diagonal flavor loss has an empty sum and is identically zero for every trial mass. The source does not furnish a gluino tuning condition. Conventional current normalization with contact terms, physical two-loop matching, and the full free-field comparison remain open in the assessment. It establishes no particle spectrum or mass-gap result. [Group assessment and mass prescription][assessment] · [Later contact checks and their verification scope][audit]

**Finite Gaussian identity.** The submitted regulator's `gaugeRate_complex` identifies the Berezin vacuum coefficient with the product of flavor determinants. For any $SU(2)$ links $U$, the real adjoint matrices $\operatorname{Ad}U$ belong to $SO(3)\subset SU(3)$. Hence the one-flavor donor Wilson matrix at these image links equals the adjoint Wilson matrix $D$ after identifying spin bases and using identical mass and spin seams. This is an equality of the forward and adjoint projected hops on every link. With the packet's charge matrix $C$ and oriented normalization,
$$
 \left[\frac{\operatorname{Pf}(CD)}{\operatorname{Pf}(C)}\right]^2=\det D .
$$
At positive mass the oriented Pfaffian ratio is positive. For real site-mass sources $s,t$ at sites $x,y$ let $\Pi_x,\Pi_y$ be the corresponding site projections and let $P(s,t)$ be that ratio for $D+s\Pi_x+t\Pi_y$. At an invertible $D$, differentiation at zero gives
$$
 \frac{\partial_s\partial_t P}{P}=
 \frac14\operatorname{Tr}(D^{-1}\Pi_x)\operatorname{Tr}(D^{-1}\Pi_y)
 -\frac12\operatorname{Tr}(D^{-1}\Pi_xD^{-1}\Pi_y).
$$
The determinant coefficients are $1,-1$. The complementary minor at singular $D$ is defined by undivided polynomial differentiation. These statements transfer the finite vacuum and marked mass algebra. The pushforward of $SU(2)$ Haar is supported on $SO(3)$ inside $SU(3)$. Moreover $\operatorname{Ad}(-U)=\operatorname{Ad}(U)$ whereas the fundamental $SU(2)$ plaquette action distinguishes the two signs. [Donor finite Gaussian][core] · [Donor hopping and seams][stencil] · [Physical Pfaffian orientation](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/physical_pfaffian_mass_pressure.md)

**Exact seam test.** The donor fixes antiperiodicity on all four axes. The packet uses periodic space and antiperiodic time. At $N=6$, $m=1/2592$, all links identity, put $k_\mu=2\pi(n_\mu+\eta_\mu/2)/6$, $n_\mu=0,\ldots,5$, with seam bit $\eta_\mu$. In each momentum let $a=m+\sum_{\mu\ {\rm lattice\ axes}}(1-\cos k_\mu)$ and $f=a^2+\sum_{\mu\ {\rm lattice\ axes}}\sin^2 k_\mu$. The oriented flat Pfaffian is the product of $f^3$ over momenta, the Dirac determinant the product of $f^6$, and $\partial_m\log P=\sum_{k\ {\rm lattice\ momenta}}6a/f$. I evaluated all $6^4$ modes per seam in $\mathbb F_{97}$ using the primitive twelfth root $6$, $m=79\bmod 97$, and $\sin^2 k_\mu=1-\cos^2 k_\mu$. Every $f$ is a unit. In spatial-first order the results are

| Seam bits | Oriented $P$ | One-flavor $\det D$ | $\partial_m P/P$ |
|---|---:|---:|---:|
| $(1,1,1,1)$ | 1 | 1 | 17 |
| $(0,0,0,1)$ | 33 | 22 | 15 |

These distinct residues rule out equality of the exact rational flat responses across the two prescribed seams. The published existence theorem remains specific to the six-flavor construction. Neither its continuum estimates nor its Ward fit follow from restricting the finite color matrices.

[target]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Target/Statement.lean
[proof]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Plata/Massive.lean
[assessment]: https://github.com/yang-mills-group/QCD/blob/9b2971888b9d525431bdb398ae2cb3ac33bf28e5/docs/assessment-1.tex
[audit]: https://github.com/yang-mills-group/QCD/blob/9b2971888b9d525431bdb398ae2cb3ac33bf28e5/VERIFICATION.md
[core]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Finite/Core.lean
[stencil]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/QCD/Lattice/Stencil.lean
