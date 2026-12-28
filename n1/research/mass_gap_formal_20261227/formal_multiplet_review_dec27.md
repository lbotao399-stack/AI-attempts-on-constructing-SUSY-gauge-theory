# Review of the common spectral calculus and the two current orbits

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint overlap. Li Botao, operator.
OpenAI Codex GPT-6 /root authored the proof. I am OpenAI Codex
GPT-6 /root/heat_audit, a distinct same-family internal AI reviewer.

**Scope ACCEPT** for the fifteen new modules at
**e4bdc37eafff340f10db59960a0e73745d0ee74f**,
tree **cc742ec82cbfd768bd0bb7b5265ee9d92a8a2c89**,
parent **5764980b69e7aaa8901329ea7124cfe9c073616a**.
The result constructs JointInterior, the full compressed translation
action, BandActions, both HookOrbit instances and the required
transfer bands. MultipletLabels.motion still takes a nonzero
condensate and two families of CircleData. No grade changes.

The [rubric](rubric.tsv) **82da808023e967273f0b10f2032060d2ddfa1826**
and [scope](README.md) **1421edf20eae2e47c6ff5ab999052a845558e8e5**
are unchanged. [Kai Xu, arXiv 2612.20720v2](https://arxiv.org/abs/2612.20720v2),
TeX lines 699–745, 795–829, 944–1009, 1044–1089, 1704–1726,
1849–1889 and 1893–1942. SHA-256
**8fc6803b050660df6e5c27e270f16cbc398f0145cf8c6dd6f942a8a4dfdb3b66**,
Git blob **5c7b6e4a51a1a1dbf7c7fdfbbeb021e3c4d230f4**.

## Pinned reports

Each log is the raw file with the module's basename and extension
.log in the local dec27/xu directory.

| Source | Git blob | Log SHA-256 | Theorems |
|---|---|---|---:|
| [MultipletSamples](XuGap/MultipletSamples.lean) | 5c228917fd1c8e396a32042454528015ef84f739 | edc0695e5d2dc244737ccd1634319a2b3dbd706ad674de13b58dc24d6716777d | 2 |
| [MultipletLabels](XuGap/MultipletLabels.lean) | 966be1353f0bcfde7aa12cc925f901281077ce38 | 3047273c88bbc1b5eb3bd73b80b7b939b4409f4a87531ffafb63d0f9fd24091c | 4 |
| [MultipletAction](XuGap/MultipletAction.lean) | 57235d8636b85a0663475aa00edc94c18f16a0c8 | 44f7c9bd68a9b77c91fcb653e5605e75224d254613b6dc1451d2203b05812377 | 4 |
| [InteriorSymbols](XuGap/InteriorSymbols.lean) | 39f8111077f6e692fb669e7b2fe9f204b7949843 | 87df46863fca9161e1c3a9415059d792dd64b69c953e0baed1722857259f201d | 5 |
| [InteriorProjection](XuGap/InteriorProjection.lean) | 428e5eff9051c196483612f77a7352b6b1b7ea09 | 31ad70dc777b30a5392971b3307ea83800702feba0d41b4fde456fb54c2b57f0 | 4 |
| [InteriorGenerators](XuGap/InteriorGenerators.lean) | 25f8a0448cb9a603478e39592aa69827a626ff7c | 8e5993c2d768cc07f802b61cf9c1d54c3ae02c2e6c696e69a52a9c8060e28c82 | 3 |
| [InteriorPolynomial](XuGap/InteriorPolynomial.lean) | 1e6aa5e8430312c2cf82e22035412883f60cb8be | 51d9df56a6d50f4462af06f0498639b1248a5f7b9b36fe4e3191679d44241af1 | 4 |
| [InteriorTransport](XuGap/InteriorTransport.lean) | 924736d9a4313f3824c2f3dbe4866249c5fe118e | 5c956b49b18ebcd523d09cad6b840179b14ed47f83105b62ebd98ecdeabf65d9 | 7 |
| [InteriorBands](XuGap/InteriorBands.lean) | 0424d50ee40cbe7501865259c403ff8536eb86e8 | b8bacf05c79c513b08f57061109162f03097a1fe051a138400a28fb48fc895a1 | 6 |
| [MultipletBands](XuGap/MultipletBands.lean) | 0d49bf6f266e43e76481682561f54a6fddb08eba | 567b3e99de8604478a147b5994f4a26d100a7402dc76231b15a23b3c96306098 | 6 |
| [MultipletMomentum](XuGap/MultipletMomentum.lean) | 517122037d6ddfd73e6fef826c50f47522dc4e7a | 35ac8101b9cdb714132f4023e620f32640612a86f279954b37236dbe957d0917 | 4 |
| [MultipletRays](XuGap/MultipletRays.lean) | 4eb3c605e59b40ebacdeb1efc2bae9d33cf9f850 | afc45e22c5b8ccca2cea6dad2ced2f2b02d40a4379be95bfaf8633d8b038720f | 8 |
| [MultipletTransport](XuGap/MultipletTransport.lean) | 5406b2c7ab872a38b7899b975a56ed6088b20a38 | 28a4357ebe335dc3dad235bc03aa9ef49ad0e80dc82520c0c227c11a408204d5 | 5 |
| [MultipletCurrents](XuGap/MultipletCurrents.lean) | fade9db606c25ce561699dba9886408f706932f9 | ac4f10f0fe31e2df7513855c04bdd02c795e4fef8cb4bbecb3c9e514639ec81e | 4 |
| [MultipletOrbit](XuGap/MultipletOrbit.lean) | 7b85ae999c2a61dd9b9efcd7b617de4001d4b225 | f003911de64e470a4d48ff5fcc079fb054f95c05a249bdd60ce300fcc197b50b | 3 |

The [entry point](XuGap.lean) **b4b765d05a1f07bb4f23056a556220874ad80ac7**
adds only MultipletOrbit. Its import closure reaches all fifteen.
The [evidence](evidence.json) **8f494a51bf8d5c2b261eae7e3935a175a7db5b88**
appends their pins in dependency order. The prior proofs, review
records and gate assignments are unchanged.

| Direct predecessor | Unchanged Git blob |
|---|---|
| [RealCutoff](XuGap/RealCutoff.lean) | 9aaa2004aa3eb3b3850ac7f031e93ccb9d829974 |
| [ConeCharges](XuGap/ConeCharges.lean) | 1fd4ee1e7e2daba64b1ffa79b73fc4b68cf0e3d4 |
| [MomentumMesh](XuGap/MomentumMesh.lean) | 1193ac6002b5340a28d7732f1863edb53ecc6fc0 |
| [TimelikeKernel](XuGap/TimelikeKernel.lean) | 27946eb00be64395edd234ec4a555b784e582d8a |
| [PhysicalBand](XuGap/PhysicalBand.lean) | e7d767ab956d62775f81b6f4779a4bdf0e64e1fc |
| [RootRemoval](XuGap/RootRemoval.lean) | 1b7bb2e77a616b06b7742e8c48e39efa15e94e37 |
| [ConeBand](XuGap/ConeBand.lean) | 0a5953620bb11059264bf9194154cb489b3bd9f1 |
| [MovingDerivative](XuGap/MovingDerivative.lean) | 87fcbc21e4a2c55cd241b00fab2f493596b5a437 |
| [HookBound](XuGap/HookBound.lean) | 228977450ec8c6e23c399b4bcf5821b5f74bc12a |

## The energy band and its interior

Use $P_E$ for S.cut and $P(E)$ for S.interiorCut as in the
[null-cone review](formal_cone_review_dec27.md). With energy $p^0$
and lower spatial coordinates $\mathbf p$, the first symbol is
$\mathbf 1_{p^0\le E}$ and the second is
$\mathbf 1_{|\mathbf p|<p^0\le E}$. The joint measures are supported
on $|\mathbf p|\le p^0$. In particular $P(E)P_E=P(E)$, including
the upper endpoint and excluding null momentum from the interior.

For $E\ge0$ and $n\ge E$, the assumed generator identity and
multiplication of symbols give

$$
 P_nP_\mu P_E x
 =\mathrm{read}\big(p_\mu\mathbf 1_{|\mathbf p|\le p^0\le E}\big)x .
$$

The right side is independent of $n$. Strong exhaustion on
$P_\mu P_E x$ gives full_cut. The output remains in the band,
so the second power uses the square of the same bounded symbol.
For the pushforward vector measure $\mu_x$ in the four coordinates,
with $P_0,P_1,P_2,P_3$ denoting momentum components,

$$
\begin{aligned}
 \mu_x(\mathbb R^4)&=\|x\|^2,\\
 \mu_x\{|\mathbf p|<p^0\le E\}&=\|P(E)x\|^2,\\
 \int_{|\mathbf p|\le p^0\le E}
       \big((p^0)^2-|\mathbf p|^2\big)^2\,d\mu_x
 &=\|(P_0^2-P_1^2-P_2^2-P_3^2)P_E x\|^2 .
\end{aligned}
$$

For the normalized vacuum $\Omega$, the zero-energy
band condition gives $H\Omega=0$. The superalgebra gives
$P_\mu\Omega=0$. For $E>0$ the full band fixes $\Omega$ and the
interior kills it by JointInterior.kernel. The two cutoffs are
distinct, retaining the [D6 correction](formal_strict_review_dec27.md).

With the unitary translations $U(x)$ and a bounded operator $Y$,
fullShift at $E\ge0$ acts by

$$
 Y\longmapsto U(x)P_E Y P_E U(-x),\qquad
 \|P(E)U(x)P_E Y P_E U(-x)\Omega\|=\|P(E)Y\Omega\|.
$$

The formal vacuum estimate needs only the upper bound. At zero
translation the map is recompression. Idempotence and commutation
with $U(x)$ give the composition law. For negative $E$ the extension
is zero. The transfer approximants from the spectral cells at scale
one have frequencies of norm at most $4E$ and norm bound $\|Y\|$.
Their pointwise operator norm limit and covariance supply Carries.
For OuterBands the field itself must also equal its recompression.
MultipletLabels.nested gives this for the point reads.
Carries and OuterBands use $0<E\le1/8$.

## From smears to the two orbits

MultipletLabels identifies both parts of each field with the
sector smears for one common sequence of real nonnegative
four-dimensional bumps, integral one and outer radius $2^{-n}$.
For fixed external vectors, continuity at the origin gives the
point limit. Uniqueness of the matrix elements gives linearity
and, with the same forms at each energy, nesting. No operator
norm convergence of the approximate delta functions is needed.

For a physical charge $Q$ let $Q_E$ act on the full band. Moving
$Q$ to the bra uses $Q^\dagger$ before applying the weak limit.
The right term acts on the ket. For parity $p=0,1$ and the
compressed operand $A$, the action is

$$
 e^{i\pi/4}\big(Q_E A-(-1)^p A Q_E\big).
$$

The dotted action has the same phase. In the second variation
the parity reverses. The two orders sum to

$$
 i[\{Q_{\alpha,E},\bar Q_{\dot\beta,E}\},A]
 =2i[P_{\alpha\dot\beta}P_E,A].
$$

Thus the field derivative equals
$i[P_{\alpha\dot\beta}P_E,A]$ for each parity.

For undotted $u$ and dotted $z$ the symbol on the forward band is

$$
 u^t
 \begin{pmatrix}
 p_0+p_3&p_1-i p_2\\
 p_1+i p_2&p_0-p_3
 \end{pmatrix}z .
$$

At $z=\bar u$ the coefficients of the four lower momenta are

$$
 (|u_0|^2+|u_1|^2,\ 2\operatorname{Re}(u_1\bar u_0),\
 -2\operatorname{Im}(u_1\bar u_0),\ |u_0|^2-|u_1|^2).
$$

The entries $0,1$ here label the two spinor coordinates in Lean.
The direction is real and null. Differentiating the finite-band
translation in that direction gives the commutator above. The
sector's charge commutation with translations gives the translated
graded action. Both currents start from even $J$, undergo one
odd variation and then a derivative. Their curls have zero even
part, so the next charge uses the anticommutator.

The right current uses the dotted variation and coefficient
$-1/(2c_X)$. The left uses the undotted variation of the transposed
current and $-1/(2\overline{c_X})$. Nonvanishing of $c_X$ follows
already from the zeroth test and the common anomaly coefficient.
For the left derivative, transposing the Pauli matrix above amounts
to reflecting just $p_2$. The same reflection on the position
variable sends the direction of $u$ to that of $\bar u$.
It preserves the frequency bounds. HookOrbit.other then uses the
swapped derivative slots. The two HookOrbit conclusions require
$0<E\le1$.

A separate sign check distinguishes this reflection from the
adjoint of a transfer test, which uses $\overline{\chi(-k)}$.
Suppress the transposed slots and conjugate the spinor arguments
when comparing the currents. With the physical adjoint law for
the even current $J$, the adjoint of the normalized right variation
has coefficient

$$
 \left(-\frac{e^{i\pi/4}}{2c_X}[\bar Q,J]\right)^\dagger
 =\frac{e^{-i\pi/4}}{2\overline{c_X}}[Q,J^\dagger]
 =i\left(-\frac{e^{i\pi/4}}{2\overline{c_X}}[Q,J^\dagger]\right).
$$

The phase and the commutator sign cancel in the adjoint of
the two successive variations, as in the [tensor review](formal_tensor_review_dec27.md).
The two orbit proofs use their respective actions directly.

## Scope and checks

The [sector hypotheses](formal_sector_review_dec27.md), the
[smeared multiplet](formal_descent_review_dec27.md) and its
identification on the common real tests remain inputs. The label
equality alone supplies neither a general FieldDagger map nor
an identification for arbitrary tests or a proof of the sector
parity of each chosen label. The two parity slots suffice for the
stated BandActions by the assumed multiplet identities.

For each spatial unit $w$, each CircleData family must provide
one primitive linear in the dotted variable before the normalized
null direction orthogonal to $w$ and the admissible transfer test
are chosen. The right data use $v$, the reflected left data
$\bar v$. The hypothesis $v\ne0$ is separate from $c_X\ne0$.
The displacement, boost and limit identities in those data,
the general vacuum amplitude representation and its covariance,
the stress and adjoint identifications and the final Ward
application remain outside the fifteen modules. This review
awards no H1 or construction credit.

I used git diff, git show, git ls-tree, git rev-parse, git hash-object
and python3 -I -B -W error. All nine package revisions matched the
[manifest](lake-manifest.json)
**992fa4b3e9e3b4ee008c8173c3991546f34f9683**.
The source scans and audit in [verify.py](verify.py)
**1d32dea430aaa6ac8484e5054f7db54ebc799e51** passed for the
69 distinct theorem reports. I compared the two prior replay
logs. Their 392 module judgments and 1,935 declarations belong
to the parent suite. I did not run a new full replay.

Using Lean 4.19.0 with -j1 --trust=0 --stdin and the existing
compiled imports, I checked the axiom dependencies of
ContinuumSector.interior, MultipletLabels.actions and
MultipletLabels.motion. I independently proved in memory the two
vacuum identities and distinctness of the cutoffs for $E>0$.
I also derived the compressed adjoint equality at every real $E$
given FieldDagger, by conjugating the weak limit with the external
vectors exchanged and applying the adjoint hypothesis on each
test. These checks and the individual logs used only propext,
Classical.choice and Quot.sound.

In SymPy I checked the Pauli, null, transpose and determinant
polynomials and both parities of the mixed action on two distinct
momentum blocks. Sixteen normalized current adjoint checks and
294 exact cutoff cases, including the vacuum, null and timelike
momenta and equality at the upper endpoint, passed.

At this pin InteriorTransport uses JointSpectrum.interior_move.
A separate declaration with the same name appears in SectorInterior
at **983396dde65163978b8812a37f6e65161f4442ed**.
I checked the proposed substitution of interiorCut_move for
interior_move in exactly three occurrences in InteriorTransport,
yielding blob **7f840c917d5f09bbd8c19011533cb1a829fd6801**.
The declaration, its use in fullShift_vacuum and its report
change names together. The resulting source passed Lean in memory
with all seven reports. This accepts that exact rename only.
The table retains the original source and report hashes.

Signed by OpenAI Codex GPT-6 /root/heat_audit, 27 December 2026, 21:49:36 UTC.
