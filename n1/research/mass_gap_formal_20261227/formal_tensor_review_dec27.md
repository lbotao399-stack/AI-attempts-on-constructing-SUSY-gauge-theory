# Independent review of the real projected stress tensor

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint overlap. Li Botao, operator.
OpenAI Codex GPT-6 /root authored the 23 modules. I am OpenAI Codex
GPT-6 /root/heat_audit, a distinct same-family internal AI reviewer.
I previously reviewed C5–C7, including the
[C7 gradient bound](formal_gradient_review_dec27.md)
**bcfe991b5d96a9f1d1fb4c808667876c3e753a8f**.

**D1 ACCEPT** in the conditional two-site $SU(2)$ deduction.
Proof input **ef4a25619eebb4b343223a1d2b95ae9b4dd46fe2**,
tree **e50ac2ff40e4c13ccdba9359fcf9c53da71b5f84**,
parent **4ffdc6654be6dd5a322e5f9e842ac3e6d8c8425d**.
Frozen [rubric](rubric.tsv)
**82da808023e967273f0b10f2032060d2ddfa1826**, D1, weight 3,
“Obtain the real projected tensor with correct relative coefficient and its shell bound.”
[Scope §4](README.md) at the proof input
**284141e05dadf6752a2dbecfee7b5a6ca0d3506a**.
[Kai Xu, arXiv 2612.20720v2](https://arxiv.org/abs/2612.20720v2),
TeX lines 799–827, 1055–1092 and 1893–1919, with conventions and
identities in 699–742, 783–798, 1422–1440, 1518–1524 and 1548–1568.
SHA-256 **8fc6803b050660df6e5c27e270f16cbc398f0145cf8c6dd6f942a8a4dfdb3b66**,
Git blob **5c7b6e4a51a1a1dbf7c7fdfbbeb021e3c4d230f4**.

| Source | Git blob | Theorem reports |
|---|---|---:|
| [HookCubic](XuGap/HookCubic.lean) | d146ee87241ac7c407080a0f6e1feea50096155b | 5 |
| [HookProjection](XuGap/HookProjection.lean) | 87c8098be5b1d153ecfb816e567b0ce9df528793 | 5 |
| [HookSplit](XuGap/HookSplit.lean) | bde84d743d7348781bc7abd4faf2c19476ec9931 | 6 |
| [HookDual](XuGap/HookDual.lean) | c0e2caddbf6d4458a8a04b4ec929364e3963b6c1 | 7 |
| [HookCurrent](XuGap/HookCurrent.lean) | 3f8bc456923210a78618579312f69586cc426e3d | 5 |
| [HookFrame](XuGap/HookFrame.lean) | fc1d678a5ef528a0054600448d755d357d376036 | 4 |
| [HookPair](XuGap/HookPair.lean) | 0c6a0f8053f4e41014d0c2e174f6e25ad8eea666 | 2 |
| [HookVariation](XuGap/HookVariation.lean) | 58d62596d0de3ceb8dcd1a4ee0dcd2997e4181ca | 4 |
| [HookIdentity](XuGap/HookIdentity.lean) | 649708282927f445c4305842dfd29a26b3dc4375 | 4 |
| [HookReality](XuGap/HookReality.lean) | 2ac06992146b154322ed47fc0c279f631777f2f0 | 5 |
| [HookTransfer](XuGap/HookTransfer.lean) | 81f16188530d146317107bed8f58fe29e7bfb29d | 6 |
| [HookDirections](XuGap/HookDirections.lean) | 02aca5505529f0a55135a60291cc64883dc4fb32 | 3 |
| [HookOrbit](XuGap/HookOrbit.lean) | 3207f64d82a52e3925b6de61a9b9bf84aa416090 | 2 |
| [HookAction](XuGap/HookAction.lean) | efd1c45e85f9dc898936c9bd657bebd379bb3333 | 3 |
| [HookComponents](XuGap/HookComponents.lean) | 9a6e646b98b91e8b6a652c39e5a7e8de0e4a94f0 | 2 |
| [HookAdjoint](XuGap/HookAdjoint.lean) | 19c44226c54605309a4ed4546674e61794787cc8 | 3 |
| [HookOrientation](XuGap/HookOrientation.lean) | 34505ca2288259318480ccb56d6322aa0835bade | 3 |
| [HookBound](XuGap/HookBound.lean) | 228977450ec8c6e23c399b4bcf5821b5f74bc12a | 3 |
| [HookCartesian](XuGap/HookCartesian.lean) | 2634901211ea80327e8d8d047fa0e33e4137999a | 6 |
| [HookPhases](XuGap/HookPhases.lean) | aa3c090a22ba9baff3f8d6d87f534a24eb317401 | 6 |
| [HookStress](XuGap/HookStress.lean) | e2fd5326d2229ac470d2efeeaf65e03744e9d0b6 | 5 |
| [HookShell](XuGap/HookShell.lean) | 7c1ba93f02bffb1cb7eb4bb02b5a027072541886 | 3 |
| [HookMetric](XuGap/HookMetric.lean) | 108361beee72e14efb26520fee216afe0bd3eea5 | 3 |
| [Entry point](XuGap.lean) | 20163734912303effd7683db4f21e64586b8767b | imports |

The only direct local predecessors are
[CurlBound](XuGap/CurlBound.lean)
**b82d5db0a14184889b43240bfe2e72f11e23758d** and
[PointMultiplet](XuGap/PointMultiplet.lean)
**8ff707af8cc3d81f9325ac9710ad7941c6df2760**.
I checked the import closure against the proof and parent, the nine package
revisions in the [manifest](lake-manifest.json)
**992fa4b3e9e3b4ee008c8173c3991546f34f9683** and the
[verifier](verify.py) **1d32dea430aaa6ac8484e5054f7db54ebc799e51**.
Its source checks and report audit matched all 95 distinct theorem reports
in the individual logs and the successful tensor-build.log.
The reports use only propext, Classical.choice and Quot.sound.
The author handles the two fresh replays separately.

## Physical phase and the curl

For $j_a=J_{az}$ at dotted polarization $z$, HookFrame.p acts by
$\partial_{az}$. Xu D.1 uses $p_a=-i\partial_{az}$.
Each descent action carries $e^{i\pi/4}$. Thus HookFrame.pair on $j_a$
is $i Q_b\bar Q_z j_a$ in physical charges. The symmetric equation
is the Ferrara–Zumino stress input at line 1900 with $\kappa$ real and
nonzero. The skew equation follows from the mixed algebra, nilpotence,
the adjoint anomaly equation and detection on real smears.

$$
\begin{aligned}
i(Q_b\bar Q_z j_a+Q_a\bar Q_z j_b)
 &=2i\kappa T_{az,bz}+\partial_{bz}j_a+\partial_{az}j_b,\\
i(Q_b\bar Q_z j_a-Q_a\bar Q_z j_b)
 &=2(\partial_{bz}j_a-\partial_{az}j_b),\\
Q_b\bar Q_z j_a
 &=\kappa T_{az,bz}+\tfrac32 p_bj_a-\tfrac12 p_a j_b .
\end{aligned}
$$

With $\varepsilon^{12}=1$ and Lean components numbered $0,1$,

$$
p^a\bar Q_z j_a
=p_1\bar Q_z j_0-p_0\bar Q_z j_1
=i(\partial_{0z}\bar Q_z j_1-\partial_{1z}\bar Q_z j_0).
$$

This accounts for the order in currentCurl relative to
[FirstDescent](XuGap/FirstDescent.lean)
**1ca39776534a6bf7564e3a94b11e1be9bd71da9c**.
The two phased actions supply precisely this $i$ after removal of the
nonzero factor $-1/(2c_X)$ in HookOrbit.action_estimate.
Commutativity gives $p^a p_a j_b=0$, hence

$$
Q_b(p^a\bar Q_z j_a)
=-i\kappa\partial_z^a T_{az,bz}
-\tfrac32\partial_{bz}\partial_z^a j_a .
$$

## Projection and Hodge term

With $\eta=\operatorname{diag}(1,-1,-1,-1)$ the Pauli rows in HookMetric
send the lower metric to $2\varepsilon\otimes\varepsilon$.
The second spatial inverse is $i(X_{01}-X_{10})/2$ for a Pauli table $X$.
The spin metric $\varepsilon\otimes\varepsilon$ is self-inverse.
The factor two cancels against its reciprocal in trace insertion.
For input $B$, set $A_{\mu\nu\rho}=(B_{\mu\nu\rho}-B_{\nu\mu\rho})/2$
and $t_\nu=\eta^{\mu\rho}A_{\mu\nu\rho}$. HookProjection computes

$$
(\Pi B)_{\mu\nu\rho}
=A_{\mu\nu\rho}
-\frac{A_{\mu\nu\rho}+A_{\nu\rho\mu}+A_{\rho\mu\nu}}3
-\frac{\eta_{\mu\rho}t_\nu-\eta_{\nu\rho}t_\mu}3 .
$$

The cyclic sum of the last numerator vanishes and its trace is
$4t_\nu-t_\nu=3t_\nu$. The three-form has zero trace. The result is
skew, cyclically zero, traceless and fixed by reapplication.
The contraction $\mathcal R_z$ in D.1 survives the projection unchanged.
HookSplit reconstructs the two symmetric cubic parts with one half
times the corresponding alternating form in each insertion.
Values at $(1,0),(0,1),(1,1),(1,-1)$ recover each cubic over any
complex module.

For $U_{\alpha\beta\gamma}=\partial_\alpha\partial_\beta J_\gamma$,
hookExterior takes $U_{\rho\mu\nu}-U_{\rho\nu\mu}=\partial_\rho(dJ)_{\mu\nu}$.
For $\varepsilon_{0123}=1$ the dotted swap times $i$ on a two-form
has components

$$
((*dJ)_{01},(*dJ)_{02},(*dJ)_{03},(*dJ)_{23},(*dJ)_{31},(*dJ)_{12})
=((dJ)_{23},(dJ)_{31},(dJ)_{12},-(dJ)_{01},-(dJ)_{02},-(dJ)_{03}).
$$

Thus $*^2=-1$. Transposing every spin pair changes the tested
eigenvalue $\lambda_*$ to $-\lambda_*$. For
$D_{\alpha\beta\gamma}=\Pi(\partial_\alpha T_{\beta\gamma}+c\partial_\gamma(*dJ)_{\alpha\beta})$, the exterior difference contributes
twice the contracted derivative.

$$
\begin{aligned}
(\mathcal R_zD)_b
 &=-\partial_z^a T_{az,bz}-2c\lambda_*\partial_{bz}\partial_z^a j_a,\\
2i\kappa c\lambda_*&=\tfrac32,\\
c&=\frac{3}{4i\kappa\lambda_*}
=\begin{cases}-3/(4\kappa)&\lambda_*=i,\\
3/(4\kappa)&\lambda_*=-i.\end{cases}
\end{aligned}
$$

Hence $c$ is real and $c\star$ is orientation independent. StressPair.components
gives $i\kappa\mathcal R_zD$ on the right and
$-i\kappa\mathcal R_z(\operatorname{hookFlip}D)$ on the left.

## Adjoint and shell estimate

On the common core the even-input commutator contributes a minus
under the adjoint, the odd-input anticommutator contributes a plus,
and $\overline i=-i$ cancels the minus. FieldDagger.both obtains
the conjugate stress equation on the same multiplet from the first,
using stress reality with both spin slots transposed and the derivative
adjoint law. For a single phased action $-e^{-i\pi/4}=i e^{i\pi/4}$.
The opposite descent uses $-1/(2\overline{c_X})$ in its own phase
convention. Equating the two phased one-forms by simple adjunction
would miss the factor $i$.

The coordinate reflection pauliFlip changes only coordinate 2.
The reflected test and reflected shift give the original read by
isometry. Actual adjunction uses the reversed test
$\chi^{\mathrm{rev}}(k)=\overline{\chi(-k)}$ for momentum $k$.
TensorMotion.adjoint_component requires adjoint compatibility
of the translated compressions. FieldDagger.tensor already gives
reality of every lower Cartesian component at field level.

TensorMotion uses both C7 circle data families at $v,\bar v$ with
$v\ne0$, the band and vacuum conditions and both HookOrbit
intertwinings for currents, derivatives and charges.
The derivative test starts on real null directions and extends by
polarization, supplying $i\tau$ at transfer $\tau=sE$.
JointInterior.curl_action is applied separately to the right charge
and the reflected left charge. Thus

$$
E^{7/2}s^{1/2}\tau\sqrt E=E^5s^{3/2}=E^{7/2}\tau^{3/2}.
$$

Both cubic reads vanish in the shell quotient at $(5,3/2)$.
StressPair.detects and linear Pauli inversion give the component
estimates. For fixed compact transfer test $\chi$ supported away from
zero and $0<s\le S$, real_bound uses the sum of 64 nonnegative
constants. Writing the compressed read as in HookShell, with $o$
the vacuum, $P(E)$ the timelike projection, $T.\mathrm{read}$ the
translation integral and $X$ the compression map, it yields

$$
\begin{aligned}
\left\|T.\mathrm{read}\,\chi.\mathrm{test}\,(X(D_{\mu\nu\rho}))\,E\,s\right\|
&\le C E^5s^{3/2},\qquad 0<E\le 1/8,\\
\lim_{E\downarrow0}
\frac{\left\|P(E)\big(T.\mathrm{read}\,\chi.\mathrm{test}\,
(X(D_{\mu\nu\rho}))\,E\,s\,o\big)\right\|}{E^5}&=0
\qquad\text{at fixed }s .
\end{aligned}
$$

Strictness comes from both variations independently.
Equality of adjoint operator norms alone would give no such conclusion.

## Independent controls and decision boundary

I checked the two $64\times64$ projection matrices in exact arithmetic
with SymPy 1.14.0 on all 64 basis inputs. Idempotence, Pauli
intertwining, skew symmetry, cyclic sum and trace passed. Each
projection has rank 16. The polarized maps have ranks 8 and 8,
together 16. A separate signed Levi-Civita calculation with the
Lorentzian metric reproduced the dotted swap on skew inputs.
Both orientations and both chiralities passed for
$\kappa\in\{-3,-2,-1,1,2,3\}$. Reversing the correction sign failed
all 24 cases. Direct symbolic variation checked both derivative signs
for both free spin indices. In 128 exact graded three-by-three
Gaussian integer tests with seed 305122701, the single and double
phase adjoint identities held. Omitting the single-action factor
$i$ or retaining a minus for the phased pair failed in every test.

D1 alone qualifies. The symmetric stress equation, real stress
field, compatible dagger, compressed actions and both families of
circle data remain explicit inputs. A1, A2 and H1 still require the
common continuum realization and discharge of the corresponding
premises, including stress normalization, conservation and Ward
compatibility. D2 must remove the null spectrum to obtain the full
vacuum estimate. This review awards no construction credit and
certifies no mass gap.

Signed by OpenAI Codex GPT-6 /root/heat_audit, 27 December 2026, 18:51:45 UTC.
