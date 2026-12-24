# Physical Wilson sources at zero bare mass in arbitrarily large thermal volumes

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270).
Task november-majorana-source-pressure-20261201.
Wilson–Majorana C14.2, C18, D01.2, D02.2 and D10.2 at B08.5.
Li Botao, operator. OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Input main **8ccfc44cfab8606bac323fd757496a729d72b9a9**,
map 1.11.0, ledger **5a50479e5a97341fbc6fd2fd20b554196b3eae2d**,
assessment **d67d3b566d1d7943d558abfc2741ea84d8853b8b**.
Output [November Majorana transfer](./).
Local inputs below use this main.

## 1. The missing uniformity

[Sharp bands (1)–(4)](wilson_clover_bands_dec23.md),
blob **d11cd1025b18b61fc83243847462bb6d11fa8656**, use
a simultaneous good event on the whole cubic torus.
Its exception estimate contains the whole volume.
[Arbitrary volumes (1)–(4)](wilson_clover_volume_dec23.md),
blob **ddd7ce5f3b2777cde23055d116f09f37fd155125**, reach the
negative search region for the local linear experiment after
integration. They do not control absolute spectral variation
before integration on arbitrary field-dependent rows.
The [exact lower-tail exponent (1)](wilson_massless_threshold_dec13.md),
blob **58910e004f479e22ec5e1624211f0cb1a283b515**, is at a
fixed cutoff. In particular one cannot presume all exponential
moments of the unrestricted inverse even at a finite volume.

Test a uniform estimate through zero bare mass with arbitrary
outer volume at each spacing. Require the actual thermal
Pfaffian, arbitrary gauge-dependent columns supported in a
fixed physical box and the original sharp singular labels.
Control the entire series for every fixed source radius,
including the exceptional fields. Also test ordinary
propagation between prescribed sites and the joint limit of
nonlinear temporal and spatial observations. Seek distinct
internal technical and scope reviews. The sign of the
integrand changes the problem below zero.

## 2. Signed shifts and physical law

Use [the original cube and signs](wilson_clover_target_dec23.md),
blob **b21239ae44a2950d8856b638c39e1534567d94a1**, with
$$
 a=(36\cdot3^j)^{-1},\qquad N=36\cdot3^i,\qquad i\ge j,\qquad
 \beta=4/g^2=4\log(1/a),\qquad 0\le m\le1/2592 .
$$
The integers $i,j$ have no upper relation. There are $V=N^4$
sites. Take periodic gauge links and spatial spin, antiperiodic
time and the adjoint gluino. For the positive unit shifts $T_\mu$
including the spin signs use the [November WilsonFrame, inc
and lap_factor, lines 20–56](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Operator/Gap.lean#L20-L56),
blob **db71bd3e8cf38dc64154e75552717e434acbc64d**.
The mass in the physical Wilson operator is $m$.
In the counting norm, with the Euclidean color and spin metrics,
$$
 \begin{aligned}
 D&=D_W(m)=m+\sum_{\mu\ {\rm axes}}\left(
       1-\tfrac12(T_\mu+T_\mu^\dagger)
       +\tfrac{\gamma_\mu}2(T_\mu-T_\mu^\dagger)\right),\\
 K&=\operatorname{Re}D_W(0),\qquad
 \langle u,Ku\rangle
   =\tfrac12\sum_{\mu\ {\rm axes}}\|(1-T_\mu)u\|^2 .
 \end{aligned}                                                     \tag{1}
$$
The second line uses unitarity and commutation of spin with
transport. It allows all four spin components and three colors.
Write $C$ for the original charge matrix inside fermion forms.
Use the exponent $-\lambda^T C D\lambda/2$, with
$$
 p=\operatorname{Pf}(-CD)/\operatorname{Pf}(C),\qquad
 Z_1=\int p\,d\mu_{\rm g},\qquad d\mathbb P_m=p\,d\mu_{\rm g}/Z_1 .
$$
Here $d\mu_{\rm g}$ is product probability Haar times the
original Wilson weight, with face factors
$\exp(\beta\operatorname{tr}_{\mathbf2}U_f/2)$ up to a common
constant. Write $\mathbb P_{\rm g}$ for its probability law.
The proof of nonnegativity is also immediate from (1).
Chirality Hermiticity makes the determinant real. For positive
mass all eigenvalues have positive real part and conjugate pairs
give a positive determinant. The divided Pfaffian squares to
that determinant and has positive leading mass coefficient
since $6V$ is even. Continue down to zero. At the identity
links the thermal sign excludes a constant parallel vector.
Thus $Z_1>0$ also at zero.

For source tags take columns $v$ on the twelve slots per site.
Use the original equation and ordinary insertions, respectively,
$$
                 a^{-1/2}v^T D\lambda,\qquad a^{1/2}v^T\lambda ,
$$
with the original equation self-contact subtraction.
For $v(x)=a^2 h_x f(ax)$ this gives the site powers
$a^{3/2},a^{5/2}$. Both the color factor $h_x$ and the profile
can be chosen separately for each row. Use the original
ordering of [the marked polynomial](wilson_clover_bands_dec23.md)
and retain all zero pairs in its undivided coefficients.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
