# Locality after the first hard gauge integral

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap C15, C17 and B08.5.
Li Botao, operator. OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Output [adjoint overlap](./). Input main **47b9693c5055198d399c2acad3f958932a399cb2**.
Map 1.11.0 [ledger](../../milestones/ledger.json)
**07af087eb41a8178346ff6de3d4ce44caab6a7a1** and
[assessment](../../milestones/assessment.json)
**834493ba045fb3cce9bbf225aa5f0ca0dd3bdc36**.
All prior repository inputs below and in this packet use this main.

## 1. The missing correlation

C15 requires the next action and its complete sources after the same
gauge and fermion step. In [the full-fiber quartic (1)](overlap_quartic_full_fiber_dec16.md),
blob **fa3d05c7b5292d13798cbfd0044b6e02e149ac9e**,
a *contracted*, anomaly-corrected four-gluino term has exponential
decay. The uncontracted term can pair its first two ends within
one cell and its last two ends in a second, distant cell. Decay
of each propagator between its own ends then gives no separation
estimate. [The gradient sum (1)](../joint65_20261211/overlap_complete_hard_gradient_20261212.md)
does not give a joint Poincaré inequality.
[The curl calculation §2](../joint65_20261211/overlap_joint_covariance_20261212.md)
uses a flat background for its limiting covariance.

Test exponential decay of the actual **conditional connected
coefficients**, with the absolute value before integration over
the unrestricted coarse links. Include the uncontracted interaction,
higher degrees and fine sources. Determine the induced chiral
contraction at zero mass in the same calculation. Seek bounds
uniform in volume and a quantitative leading response. A constant
depending on the worst conditioning field or a statement on just
one flat fiber would not suffice. Require distinct technical and
scope review.

## 2. One physical step

Use [the original map §§1–3](uv20_exact_blocking.md),
blob **f1c9be16f985bef85869c7c86f04981537aa3ca4**.
With lattice spacing $a=(32\cdot3^j)^{-1}$, $N=32\cdot3^i$,
$i\ge j\ge1$, take periodic links and spatial spin, antiperiodic
temporal spin. Use $\beta=4/g^2$ as in
[pressure §1](overlap_joint_pressure_dec24.md). The estimates
below only need sufficiently large $\beta$ and the specified
size compared with the auxiliary cubes. Each cell of side three
has 81 fine sites and one retained site. Write $V_c=(N/3)^4$.
Keep the [original smooth gauge law](gauge_weight.md)
$d\mu_\beta$ with product probability Haar, full spin and three
adjoint colors, the Hermitian Wilson kernel $H$, grading $\gamma$
and the [November half overlap, lines 14–64](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Lattice/Overlap.lean#L14-L64),
blob **87963f7dd352d0ef4ef29b075298251b2d95ad86**.
With the source charge $C$, positive exponent
$+\lambda^T C D_m\lambda/2$, $0\le m\le1$, set
$$
 D=(1+\gamma\operatorname{sign}H)/2,\qquad D_m=m+(1-m)D,
 \qquad L_m=D_m+Q^TQ,\qquad G_m=L_m^{-1}.
$$
Here $Q=Q_3$ is the signed adjoint tree average with entries
$1/9$ times transport. The [Wilson gap, lines 128–216](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Operator/Gap.lean#L128-L216),
blob **db71bd3e8cf38dc64154e75552717e434acbc64d**, and
[physical lift](donor334-first-lift-review.md),
blob **d0bd21d8692ef4d1de681883eb755b874efed6f1**, give
$$
           1/2\le H^2\le49,\qquad
           \operatorname{Re} L_m\ge1/156,\qquad
           \operatorname{Pf}(CL_m)>0 .
$$
Here $\operatorname{Re}$ denotes the Hermitian part.
In [the full joint formula (5)](all_source_first_lift_envelope.md),
blob **00c51c9ee871d9667cdcf42cfedfa35d1a6a4d99**,
write $C'$ for the charge on the retained space. For the retained
field $\chi$ with mean $Q\lambda/\sqrt3$ and left fine sources $\eta$,
the exact density after fine Berezin integration is
$$
 \begin{aligned}
 T_3&=3^{-6V_c}\operatorname{Pf}(CL_m),\\
 A_U&=\tfrac32\chi^TC'(1-QG_mQ^T)\chi+
               \sqrt3\,\eta^T G_m Q^T\chi+\tfrac12\eta^T G_m C^{-1}\eta,\\
 &\hspace{18mm} T_3\exp A_U\,d\mu_\beta .
 \end{aligned}                                                       \tag{1}
$$
The notation $A_U$ here denotes the source quadratic.
The original field orders, including $\lambda=a^{3/2}\lambda_{\rm physical}$,
are unchanged. The independent noise covariance in field order
is $-C'^{-1}/3$. In particular, $\ker D$ may be nontrivial.

The coarse field is the array of ordered straight products of
three links. Write $C(X,\mu)$ for a coarse link as in
[whole coarse Haar §§1–2](../joint65_20261211/whole_coarse_haar_covariance_20261212.md),
blob **811434d856895a272c14a55992e59a220797a380**.
A link with its arguments is distinct from the spin charge.
Write $E$ for expectation in the probability proportional to
$T_3\,d\mu_\beta$, and $E_c$ for its conditional expectation at
these coarse links. Thus the marginal action in question uses
$$
               \log E_c e^{A_U}
$$
together with the log of its actual body density relative to
coarse Haar. The estimates use positive fibers up to null sets.
After the remaining $\chi$ integral the vacuum weight is
$\operatorname{Pf}(CD_m)$, a different weight. The first-step
bounds must not be used as estimates of a ratio of those two
partition functions. In particular the positive-mass estimate
[joint body (5)](overlap_joint_body_dec24.md) is an expectation
of a logarithm. Jensen gives the reverse of the desired upper
bound on the logarithm of the integrated ratio. Neither that
argument nor translation of an inserted grid supplies the
present conditional correlation estimate.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
