# The Ward mass after integration over both pulse signs and four Cartan holonomies

Li Botao, human operator. OpenAI Codex. Issue [107][issue], B08.3, Wilson–Majorana route, input [c5fc46b7][input]. The physical test uses two independent copies of the same restricted gauge measure. The unrestricted negative-endpoint numerator is the first missing estimate.

Take $N=3t\ge36$, $\beta=4\log N$, $|m|\le1/2592$ and $a=1+m$. There is a mass-independent open subset of the original link space on which the restricted signed vacuum and Ward denominator are positive throughout this cap. Write $\mathfrak m_N$ for the quotient of the original, independently integrated numerator and denominator on this subset. Then
$$
 \left|\mathfrak m_N(m)-\frac{a-a^{-1}}2\right|\le10000N^{-21},
 \qquad \mathfrak m_N'(m)>1/4.                                      \tag{1}
$$
Its numerator has opposite strict signs at the two endpoints. Its unique zero has $|m_\star|\le20000N^{-21}$, and $N|\mathfrak m_N(0)|\le10000N^{-20}$. The measure is ordinary product Haar restricted to an explicit family of neighborhoods, with the original Wilson weight and oriented Majorana coefficients inside the integrals. All four relative pulse assignments and all four diagonal holonomies are integrated.

The massive-QCD proof moves the complete source through a Gaussian elimination and retains its vacuum factor. Here color three is an invariant summand, so the corresponding Majorana factorization follows by multiplying the two Berezin integrals, also at a zero in the charged summand. The massive-QCD source estimate bounds readings by an integrated norm. The chiral construction bounds the difference between two readings on the specified marks. Below the norm estimate is paid only on the specified restriction. [QCD Gaussian and marked marginal][schur] · [QCD integrated norm][norm] · [Chiral marked comparison][rate]

## The four holonomies and the charged Pfaffian

Use the [quantized magnetic field and two electric pulses][cartan]. The magnetic field has fundamental $12$ plaquette $\exp(-2\pi i\sigma_3/N^2)$ and magnetic clover $b=2\sin(2\pi/N^2)$. The electric direction-one link is $\exp(-i\sigma_3\phi_s)$ at time $s$, with $\phi_1=\pm\epsilon_N$, $\phi_{t-2}=\pm\epsilon_N$, $\epsilon_N=\sin(\pi/(2N))/16$, and zero angle elsewhere. Take the two signs independently with equal weights. For each history take uniform spacetime translations, independent link-center signs, and independent uniform diagonal elements $h_\mu\in U(1)\subset SU(2)$ multiplying every link in direction $\mu$ on the left. All these link representatives commute. The plaquette traces and the neutral color-three propagator are independent of $h_\mu$. The power map sends each $h_\mu$ to a Haar-distributed cycle holonomy $h_\mu^N$ relative to the seed field.

Let $F_0$ be the flat spatial slice density at the chosen spatial holonomies and mass, and let $F_\pm$ be the densities on the two possible pulse slices. Let $F_B$ denote the static magnetic density. They are strictly positive on the complete $6N^3$-mode Fock space. The canonical formula is a congruence of $\det B_m\,\Gamma(B_m^{-1})$ by $\exp(-c^T A_{\rm can}c/2)$, with $aI\le B_m\le(a+6)I$ and $\Gamma$ the exterior second quantization. The spatial determinant is retained on each slice. Multiplying the coherent kernels glues adjacent creation and annihilation variables, and closing the ordinary trace gives the antiperiodic seam. A uniform Cartan temporal link can be moved to the seam since all spatial links commute with it. Its Fock action there is $\Gamma(\operatorname{Ad}h_0^N)$ on all site and spin copies, up to inversion of the holonomy according to seam orientation. Temporal Haar averaging gives the orthogonal projector $\Pi_0$ onto **total Cartan charge zero**. It commutes with every slice density. This integration imposes a single global Cartan charge constraint. [Canonical Fock formula and its Berezin normalization][fock]

For fixed spatial $h_\mu$, the magnetic vacuum after time-holonomy integration is $\operatorname{Tr}(\Pi_0F_B^N)>0$. Write $p_{\eta\xi}$ for the analogous electric Pfaffian with first and second pulse signs $\eta,\xi$. The numbers of intervening unmarked slices are $j=t-4$ and $l=N-t+2$. Cyclicity gives
$$
 p_{\eta\xi}=\operatorname{Tr}(\Pi_0 F_\eta F_0^j F_\xi F_0^l),\qquad
 \frac{p_{++}+p_{--}-p_{+-}-p_{-+}}4
 =\frac14\|F_0^{j/2}(F_+-F_-)F_0^{l/2}\Pi_0\|_{\rm HS}^2.              \tag{2}
$$
Replacing the difference by the sum yields the all-positive-sign average of the four vacua. It is strictly positive. Formula (2) does not require an individual mixed trace to be positive.

For strictness in (2), take the fully occupied vector. Its charge is zero since each adjoint rotation has determinant one. The creation exponential and the middle factor fix this vector. Projecting $(F_+-F_-)|{\rm top}\rangle$ onto the two-hole states has squared norm $\|A_+-A_-\|_{\rm HS}^2/2$. Here $A_\pm$ are the native pairing matrices on the pulse slices. A direction-one adjoint rotation changes by a rank-two matrix of squared Hilbert–Schmidt norm $8\sin^2(2\epsilon_N)$ between the two signs. Multiplication by the common orthogonal twist preserves that norm. In $T_1-T_1^\dagger$ the two shifts have disjoint matrix support for $N\ge3$. The squared spin norm of $\epsilon\sigma_1$ is two and the squared prefactor is $1/4$. Including all spatial sites gives
$$
 \|\operatorname{proj}_{\rm two\ holes}(F_+-F_-)|{\rm top}\rangle\|^2
       =4N^3\sin^2(2\epsilon_N)>0.                                    \tag{3}
$$
The projection preserves charge. In particular (2) is strict at **each** spatial holonomy. Quantitatively, with $q=6N^3$ every $F$ has lower bound $\ell I$, $\ell=e^{-3q}\min(1,a)^q$. Indeed $\|A_{\rm can}\|\le3$ and its skew normal form gives $\|c^T A_{\rm can}c/2\|\le3q/2$. In the occupation basis the middle factor is a product over unoccupied eigenvalues of $B_m$. Thus the right side of (2) is at least $N^3\sin^2(2\epsilon_N)\ell^{N-2}$. This argument integrates the charged vacuum even at holonomies where division by a fieldwise Pfaffian would be singular.

## Center signs and the two integrated histories

Let $q_p=\operatorname{tr}_{\bf2}(U_p)/2$ on the chosen representative, $z_p$ the product of the four link signs around face $p$. On each family $q_p\ge15/16$. Both pulse signs have identical $q_p$. The Wilson law conditional on the center orbit is proportional to $\exp(\beta\sum_{p\,{\rm plaquettes}}q_p z_p)$. The link-sign map onto attainable face signs is a group homomorphism with equal fiber cardinalities. A negative face meets four distinct elementary cubes. Each needs another negative face by cube parity, and each such second face can serve only one of the four cubes. The total number of negative faces is even since each link meets six faces. A nonempty support therefore has at least six faces. Divide by the all-positive face term and sum over arbitrary face subsets. With $x=6N^{4-8(15/16)}=6N^{-7/2}$, this gives
$$
 p_{\rm bad}:=\Pr(\exists p:z_p=-1)\le e^x x^6/6!\le66N^{-21}.          \tag{4}
$$
The good event includes every flat center holonomy.

Use $c_i,s_i,\tau_i$ for the two original spin readings of the mass insertion, supercurrent and mixing current ($i=1,2$), in the neutral contraction before multiplying by the charged and neutral vacuum. On each lifted field the two-clover contraction picks only neutral color. Its undivided Grassmann coefficient is the complete vacuum times this free contraction, by invariant-block factorization; the neutral operator is invertible even at $m=0$. Average each origin independently on each history, with the antiperiodic seam transported. The magnetic family has $\tau_i^B=0$. On the electric family only the slices $0,1,2,t-3,t-2,t-1$ can have a clover. At lags $t,t+1$ there is no pair. At $t-1$ the sole pair is $0\to t-1$. Reversing either pulse reverses every surviving electric contraction. Thus $c_i^E=0$ and $s_i^E=-\tau_i^E$ on the averaged clocks, including nonflat center lifts.

Use bars for the separate center expectations, taking the electric $\bar\tau^E$ at $++$. After the torus, sign and translation averages the three physical columns are $w_B\bar c^B$, $w_B\bar s^B-w_E\bar\tau^E$, $w_E\bar\tau^E$. Here $w_B>0$ includes the magnetic vacuum. The electric $w_E>0$ includes precisely (2), integrated over spatial holonomies. Both weights include their respective center partitions and the positive prior fraction of their family. The independent determinant and numerator thus have common factor $w_Bw_E$. After removing it they are exactly
$$
 D=\bar c_1^B\bar\tau_2^E-\bar c_2^B\bar\tau_1^E,\qquad
 P=\bar s_2^B\bar\tau_1^E-\bar s_1^B\bar\tau_2^E.                       \tag{5}
$$
Normalizing each column by the same restricted signed vacuum divides both products by its square. Taking an expectation of the fieldwise quotient would give a different reading. [Original physical spin rows][ward] · [Independent histories and center disintegration](regular_reference_ward_moments.md)

## Size and mass derivative of the error

Write $E=|\log a|$, $L=(a-a^{-1})/2$, and $e=\sin\epsilon_N$. At trivial face signs the two neutral spin propagators are $G_+(u)=a^{N-u-1}/(1+a^N)$ and $G_-(u)=-a^{u-1}/(1+a^N)$ for $0<u<N$. The native spin traces give $s_i^B=-L c_i^B$. At the sole electric origin the extreme clovers are $+e,-e$. The flat determinant and numerator of (5) obey
$$
 D_0=\frac{4b^2e^2}{N}\{G_+(t)G_+(t-1)+G_-(t)G_-(t-1)\}
 \ \ge K,\qquad P_0=LD_0,\qquad
 K=\frac{b^2e^2}{a^2N}\exp[-E(2t-1)].                                  \tag{6}
$$
Indeed one of the two direct thermal images has modulus at least $e^{-Eu}/(2a)$ at both lags. The factor $1/N$ is the time-origin average.

For arbitrary face signs the spatial slice-to-slice free inverse at cyclic time distance $u$ has operator norm at most $2e^{-Eu}/a$. To verify this put $W=\sum_{i\,{\rm spatial\ axes}}(1-\cos p_i)$, $A=a+W$, and $2A\cosh\omega=A^2+1+\sum_{i\,{\rm spatial\ axes}}\sin^2p_i$. Subtracting $2A\cosh E$ gives $(2+a-a^{-1})W+2\sum_{i<j\,{\rm spatial\ axes}}(1-\cos p_i)(1-\cos p_j)\ge0$. Fourier inversion of the temporal scalar denominator gives the two antiperiodic images with common divisor $1+e^{-N\omega}$. Each numerator at nonzero separation is $(A-\cosh\omega)I-i\gamma\cdot\sin p\ \pm\gamma_0\sinh\omega$, over $2A\sinh\omega$. The identity $(A-\cosh\omega)^2+\sum_{i\,{\rm spatial\ axes}}\sin^2p_i=\sinh^2\omega$ bounds each image coefficient by $1/A$. At zero separation the inverse is $I/(2A)$ plus $(A-\cosh\omega-i\gamma\cdot\sin p)\tanh(N\omega/2)/(2A\sinh\omega)$, of total norm at most $1/A$. Continuity covers $\omega=0$. Parseval gives the slice estimate. The mass derivative is minus the square of the inverse. Cyclic convolution and the triangle inequality give the derivative bound $4N e^{-Eu}/a^2$.

The two spatial source factors, after averaging the probe origin, have norms at most $N^{3/2}$ and $N^{-3/2}$ times their maximal clovers. The four-dimensional spin trace costs four. The magnetic clover is bounded by $b$, the two electric extreme clovers by $e$. The time difference supplies $1/2$ on the sole active electric pair. Therefore
$$
 |c_i^B|\le8b^2 e^{-Et}/a,\qquad
 |s_i^B|\le8b^2 e^{-E(t-1)}/a,\qquad
 |\tau_i^E|\le4 e^2 e^{-E(t-1)}/(aN).
$$
Differentiating each row costs at most $2N/a$ times its displayed majorant, including at $m=0$. The field-pair integrands of (5) are bounded by $64K,64e^E K$ for $D,P$ respectively. Each of their derivatives is bounded by $258NK$. The center probability is mass independent. Outside probability $2p_{\rm bad}$ the integrands coincide with their flat values for every $m$. Thus
$$
 |D-D_0|\le256p_{\rm bad}K,\qquad
 |P-LD|\le129p_{\rm bad}K,\qquad
 |P/D-L|\le130p_{\rm bad}.
$$
For the derivative, $|L'|\le2$, $|L|<1/1000$ throughout. Only the bad event contributes to $(P-LD)'$, of magnitude at most $2p_{\rm bad}(258N+128+258N/1000)K$. The derivative of the reciprocal contributes at most $130p_{\rm bad}\,258NK/D$ to the ratio error. Consequently
$$
 |(P/D)'-L'|\le40000Np_{\rm bad}<1/8.                                  \tag{7}
$$

## An open restriction with the same signs

In the compact product of all link groups use maximum link chord distance. The four directionwise constant Cartan multipliers form a compact subgroup. Translations and center flips of the magnetic seed and each electric seed give a finite union of cosets of this one subgroup. Keep each distinct coset once. For each electric seed the same number occurs. Indeed the links outside the marked slices force any constant phase relating two center lifts to be a center element. A translation preserving the two active slices must have zero time displacement since $2(t-3)\ne N$ and $0<2(t-3)<N$. The signs at the two slices are then individually fixed. Spatial translations preserve each electric seed. Center overlaps within each family have equal multiplicities by the subgroup action. Magnetic and electric cosets are disjoint by their distinct plaquette planes. Thus uniform coset counting gives the equal four electric priors used in (2); the magnetic-to-electric prior ratio may be arbitrary and positive.

Take the union of equal-radius open tubes about all these cosets. When disjoint they have equal Haar volume by right invariance. Inside a tube the average of any integrand under the left torus action differs from its mean on the central coset by at most its modulus of continuity at the tube radius. This holds also for its first mass derivative, uniformly on the cap. The original undivided cofactors and their derivatives are smooth even at a charged zero. The limit of normalized Haar restriction is therefore the orbit measure used in (5), in each of these readings. The strictly positive restricted vacuum and denominator have positive minima on the fixed-$N$ cap. Equations (4)–(7) now give (1) on a sufficiently small, mass-independent tube. In particular $L'=(1+a^{-2})/2>1/2$. This proves uniqueness and the stated root bound.

One can use radius $\exp(-C N^4)$ with one sufficiently large constant $C$. Within a seed type two distinct cosets differ in a ratio of two parallel links. In the magnetic type its nonzero angle modulo $2\pi$ is at least $\pi/N^2$, by flux quantization and the center signs. In the electric type its angle is an integer multiple of $\epsilon_N$ with coefficient of modulus at most four, possibly shifted by $\pi$. Between seed types the adjoint $12$ plaquette distinguishes them by a chord bounded below by $c/N^2$. The link products are uniformly Lipschitz, giving coset separation at least $c/N^2$.

For the normalized prior on the cosets, each family's prior fraction is at least $1/(5N^4\,2^{4N^4})$. Within each family the trivial center assignment costs at most $4N^4\log2$ in negative log probability. Its unweighted magnetic action is $N^4(1-\cos(2\pi/N^2))\le2\pi^2$, and its electric action is $4N^3(1-\cos\epsilon_N)\le2N^3\epsilon_N^2$. Equations (2), (3), (6) and the slice floor $\ell$ give lower bounds $\exp(-C_1N^4)$ on the positive orbit vacuum and on its **undivided** determinant, uniformly in $m$. For the vacuum use the positive magnetic term and the squared sum in the electric average. The Lipschitz bounds for all six undivided Wilson-weighted rows, the vacuum, and their first mass derivatives are at most $\exp(C_2 N^4)$. To see this, expand the two source rows in the site basis. The vacuum and all resulting Pfaffian minors are bounded by $13^{6N^4}$ from the Wilson stencil norm and the exterior determinant bound. A mass derivative or link derivative replaces one matrix pair by its bounded derivative and leaves a smaller minor. The mixed derivative costs at most two such replacements. The number of choices, the source sums and the link sum in the maximum-chord metric are polynomial in $N$. The Wilson weight is at most one and its link derivative costs at most $C\beta$ per link. These estimates also bound the raw products and their derivatives. Division after integration costs at most $\exp(C_3 N^4)$ in the $C^1$ comparison. Increasing $C$ makes the error at most $N^{-21}$ in both the quotient and its derivative.

The full Haar numerator also contains every pair with one or two histories outside this open restriction. Its signed contribution relative to the restricted determinant is uncontrolled. Estimates (1)–(7) give no score change on B08.3.3.

Distinct OpenAI Codex AI reviews by scope_review and transfer_review checked the free slice bound, independent origins, mass derivative, temporal charge projector, two-hole coefficient and equal Haar tube weights. [Exact finite replay](check_cartan_holonomy_ward.py)

[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/c5fc46b7f2e0f88316d67a1b1575296d3e7c2f72
[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[schur]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/QCD/Grass/Schur.lean#L57-L78
[norm]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Reservoir/Norm.lean#L17-L21
[rate]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/Marked/Journey/Roll.lean#L50-L62
[cartan]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/cartan_fields.md
[fock]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/stage35_followup_20261124/sources/signed_mass_transfer_boundary.md#L9-L44
[ward]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f8a66b7bac4860f046683220c4a23f2fb3bf5db2/n1/research/cliff40_20261126/15/b08_numerator_conditioning/mass/sources/original_condition.md#L52-L87
