# Review of the physical point estimates and gap from circle data

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint overlap. Li Botao, operator.
OpenAI Codex GPT-6 /root authored the proof. I am OpenAI Codex
GPT-6 /root/heat_audit, a distinct same-family internal AI reviewer.

**Scope ACCEPT** at **2c985bea604526bfae043c9c74cc8e51707c94fb**,
tree **237e9ba195bbbf9b38a381ba303f8acd54f873a1**,
parent **a73245244d5e6245f7209d64bc9082d078cd7d1e**.
The new import closures of PhysicalEvenFamily and GapFromCircles
contain 34 and two modules respectively, with no shared additions.
**H1 remains open. No new gate credit.**

[Kai Xu, arXiv 2612.20720v2](https://arxiv.org/abs/2612.20720v2),
TeX lines 699–726, 796–815, 940–1008, 1071–1214,
1704–1846 and 1893–1942. SHA-256
**8fc6803b050660df6e5c27e270f16cbc398f0145cf8c6dd6f942a8a4dfdb3b66**,
Git blob **5c7b6e4a51a1a1dbf7c7fdfbbeb021e3c4d230f4**.
[Rubric](rubric.tsv) **82da808023e967273f0b10f2032060d2ddfa1826**.
[Scope](README.md) **1421edf20eae2e47c6ff5ab999052a845558e8e5**.

## Odd fields and transfer

With input energy projection $P_e$, the time-smoothed odd field
retains all output intervals. At fixed $0<e\le1$, polynomial field
growth $C(1+E)^m$ gives on output interval $n$ the bound

$$
 e^{-5}C(1+(1+n)e)^m\le e^{-5}C2^m(1+n)^m.
$$

The factor $e^{-5}$ comes from the scaled test and its Jacobian.
The boost estimate uses $e=1$. Spatial regularization converges
in each time integral and then in the summable column in operator
norm. For real short smears the conjugate label implements the
formal adjoint. Locality at scaled separation greater than 24 gives,
on a common input $v$, for columns $A_x,B_y$ and their conjugate
columns $A_x^\dagger,B_y^\dagger$,

$$
 \langle A_x v,B_y v\rangle+
 \langle B_y^\dagger v,A_x^\dagger v\rangle=0.
$$

Here the dagger labels the column of the adjoint field. The output
cut enters after this identity. A time bump of outer radius at most
$1/4$ permits removal on the unit band with factor two.

For transfer $k=p'-p$ from momentum $p$ to $p'$, rotate the
spatial axes first. In these axes the boost sends $k$ to $k'$ with

$$
 k'_0+k'_3=(k_0+k_3)/E,\qquad
 k'_0-k'_3=E(k_0-k_3),\qquad k'_\perp=k_\perp .
$$

The dual spacetime action pulls the boosted spatial translation
back by the inverse position map. The joint phase is
$\exp(i x^\mu k_\mu+i y^\ell k'_\ell)$ for the original shift $x$
and boosted spatial shift $y$. Both signs agree with the lower
spatial momentum convention. For the implementing unitary $W_g$,
the assumed point weight $j$ gives the compression of the transformed
unit-band field $E^j W_g^{-1}A(1)W_g$ to $P_E$. OddWeight requires
a single odd target label valid for every $0<E\le1$. Existence of
boosts alone gives no such field identity.

For a test supported in radius $B$, transfer scale $\tau=sE>0$ and
widths $B\tau,B\tau,B\tau/E$, the power is

$$
 E^j\sqrt{(B\tau)^3/E}=B^{3/2}E^{j+1}s^{3/2}.
$$

## Rotations and strict interior

The rotation argument uses a locally compact second countable
topological group, continuous momentum action, all proper rotation
lifts and strong continuity on vectors. AxialSpin.momentum_cont
supplies the momentum continuity when spin data are present.
Compact subsets give closed sets of lifted rotations. Baire's
theorem gives interior for one translate of a small symmetric
neighborhood. Pairing lifts $g,h$ there gives $g^{-1}h$, realizing
the inverse cap rotation near the identity. A decreasing countable
basis yields one choice continuous at the pole. The cap grid is
finite at each energy, so no measurable section is required.

The direct and conjugate columns transform under rotation
with coefficients $c_i$ and $\bar c_i$ respectively.
Grading discards even summands. For two rotations with coefficients
$c_i,d_j$ both locality terms acquire $\bar c_i d_j$ because the
adjoint order reverses. The common radius persists for differences.

The timelike cut $|\mathbf p|<p^0\le E$ is transported exactly to
its boosted image $\mathcal B_E$. It lies at energy at most one
with both transverse coordinates bounded by $E$ and
$0<p^0-|\mathbf p|\le2E^2$ in boosted coordinates. For the full
time-smeared vacuum measure $\mu$, low-energy threshold $d>0$,
locality constant $C$, residual tolerance $\epsilon>0$ and cap
radius $\delta>0$ chosen for that tolerance, the inherited bound is

$$
 \frac{\mu(\mathcal B_E)}{E^2}
 \le Cd+2\epsilon+
 \frac{128\,\mu\{p\mid 0<p^0-|\mathbf p|\le2E^2\}}{(\delta d)^2}.
$$

The strip decreases to the empty set even with null atoms.
Fix $d,\epsilon,\delta$ before taking $E\downarrow0$, then let
$d,\epsilon$ decrease to zero. Smear removal, boost covariance and
isometric translations give the strict timelike vacuum limit after
division by $E^{j+1}$.

## Even fields

For normalized Weyl spinor $u$, use $Q_u$ and $\bar Q_{\bar u}$
on the energy band, with null direction $n=\mathrm{spinRay}(u)$.
Both charge norms are at most $2\sqrt E$. They annihilate the
vacuum and commute with the same timelike projection. The two
descent actions both carry $e^{i\pi/4}$. On an even field $A$,

$$
 i\big(\{Q_u,[\bar Q_{\bar u},A]\}+
       \{\bar Q_{\bar u},[Q_u,A]\}\big)
 =i[\{Q_u,\bar Q_{\bar u}\},A]
 =2i[P_n,A]=2\partial_n A,
$$

where $P_n$ is the band momentum along $n$. On a compact patch
avoiding $k_\mu n^\mu=0$, division uses the multiplier identity
for the derivative with factor $i\tau$. Thus

$$
 \frac{\sqrt E}{\tau}E^{j+3/2}s^{3/2}
 = E^{j+1}\sqrt{s}.
$$

MultipletLabels.even_family takes OddWeight at $j+1/2$ for each
inner variation of the even part. The strict limit uses fixed
$s>0$. The result concerns a single ray. It does not supply the
weight laws for a spanning family of physical labels or the uniform
bounds on scaled separated products.

## Gap implication

Identifies assumes equality on the real approximate identities.
Uniqueness of the weak limit gives equality of each compressed
tensor coordinate at every energy. The [strict vacuum estimate](formal_axial_measure_review_dec27.md)
**3519dbf5875a586c5a022f0a5efb5dd87ab55666** then supplies the
two bounds for sector_lift. The shell translation agrees by
recompression. The [sector argument](formal_sector_review_dec27.md)
**8d83a9fe22b351e91534d326e17c14a3955cc48e** applies tensor_split
at $1/8$ and gap_of_split to the same labels. For some $e>0$,
Hamiltonian $H$, vacuum $\Omega$ and every joint support point $p$,

$$
 HP_e=0,\qquad P_e\mathcal H=\mathbb C\Omega,\qquad
 p=0\ \text{or}\ (p^0)^2-|\mathbf p|^2\ge e^2.
$$

AxialSpin.gap_of_circles assumes the sector, labeled multiplet,
spin and dagger data, real stress relation with nonzero coupling,
allowed star eigenvalue, nonzero condensate, shell range $R\ge1$, both circle
families including the reflected current and conjugate condensate,
coordinate identification, self-conjugate labels, OperatorLocality,
WardLocality and StressSystem. The circles still require a common
primitive per spatial separation direction, two-site motion,
uniform scaled estimates and endpoint limits. The new point estimates do not construct these
inputs. The conclusion applies within a supplied sector.

## Evidence

The proof input adds only the 36 files below. The [entry point](XuGap.lean)
**607dd05b5278308c602f0ffb6c10f3e92d05c215** and [evidence](evidence.json)
**a408ea04728bd557f96de0da626cb94a0550f8bd** still cover the parent.
I checked the source diff, both import closures, direct predecessor
pins, forbidden constructs and 136 distinct theorem reports using
the [verifier](verify.py) **1d32dea430aaa6ac8484e5054f7db54ebc799e51**.
Only propext, Classical.choice and Quot.sound occur in those reports.
I independently expanded the graded products and checked mass,
interior and endpoint identities on 1,445 exact rational longitudinal
boost cases. I did not run Lean or verify a fresh integrated replay.
Each log hash covers the raw module basename with extension .log
under local dec27/xu.

| Source | Git blob | Log SHA-256 | Theorems |
|---|---|---|---:|
| [BoostAxes](XuGap/BoostAxes.lean) | 976f759dcb1136586e304e9982bb49eb13de4b48 | 08985bf906189fde0e3b89b04be10c9a15908bd9dad07704c71f29e782ba7d40 | 5 |
| [BoostField](XuGap/BoostField.lean) | 55bf66bccea9a0f8fde8468ca1de910eac93019a | 2691def71745dc62f97e4cca133a5d92e8c07ae1c766fdbaef5d245b67e85f80 | 4 |
| [BoostOddPoint](XuGap/BoostOddPoint.lean) | 298827e91a2e09ecf3d9897cf1ea5c374ae39889 | b3ac43a1a8fe4e6d7fee2716ae694963ac21008025bfc34a918ab4ff76cde302 | 3 |
| [BoostOrbitLaw](XuGap/BoostOrbitLaw.lean) | d91e413dfcf4455f6f649cc2da154d42d91ca0e3 | 4a2a2a5785d167745e8b139da0186bae336d7ce120f1dd2fd1e74b658e96f596 | 5 |
| [BoostPull](XuGap/BoostPull.lean) | 6d05bc0e20c1efe1612a9f3fec24f0336351d35f | 7eee1a9b5c5c6292a7a08bb4edb539c9ae267285d7b382716e13861b2f01d36f | 6 |
| [BoostRegion](XuGap/BoostRegion.lean) | 803205c61cd65444699967e1e1f1fb5f0dbf9505 | 9519616959e9b16827afc0510b6c42a99ba7b2b42c738228261b9b05f7536b47 | 5 |
| [GapFromCircles](XuGap/GapFromCircles.lean) | eb14955e53b83e68fe068ff4ff4bb7e4c9b64332 | 5942face943f44ca331554db838f8ff0b15d0f78a4edf0c9c25cacd72b92d8b5 | 3 |
| [InteriorVacuumShift](XuGap/InteriorVacuumShift.lean) | 04d56bd93d2cbac47d636dbb554fe0f030aff190 | d8c99da4b990f8225a1da68411c0372b09aebdb73e695d337224634c32c26fd7 | 3 |
| [OddApproximation](XuGap/OddApproximation.lean) | 947db6ef52c3ff223237445f0fa174acf5b079bb | fc109873771429e29a600dea9d238d7217ef59409ee742216ab2aa52feb6fcbe | 5 |
| [OddClock](XuGap/OddClock.lean) | a0c92d4569cd4eeec8c896c0d5976f4a98d863b7 | 84acdbcd2ae6e80c1fe9d7269b9bc3a9efdcdea073352ce65ccdcf0c8172c358 | 5 |
| [OddLocalPair](XuGap/OddLocalPair.lean) | 64d1e7a0767e51fa7516f398a022a452b3cd4a01 | 91339dad01d4f087c6bfae78f4dfa414abd73c2335ea65fd37f7f13aa3e425a0 | 4 |
| [OddPhysical](XuGap/OddPhysical.lean) | 544eb158fad96ef542da8e287106b2aec33bff7c | fb6bf72a62587258e01ba86ab8e4bad744a995af115129cde0b0d424ffdb6f94 | 5 |
| [OddPointBox](XuGap/OddPointBox.lean) | ea7c5c7157480c099d7269edd61a2e9bd38f1236 | 6e62c151cd9e979f7ba20a62230934519ef7883daddc2586b4788d26381b2a35 | 3 |
| [OddRecovery](XuGap/OddRecovery.lean) | 4b09621ea55b70deb24ccc4cf2eece2eb74b2839 | 7656bd586e372fc506ddf5ecba55a22c0a3aed6b0066eb7c85ac324a87bee2e3 | 4 |
| [OddSample](XuGap/OddSample.lean) | d57447082982250dc62b98bccc5579582b24fc1e | 25ea33d7d626453c1e99faf982e6e0a7ba6f37060f240c5f4282ed4b49c11f70 | 3 |
| [OddScale](XuGap/OddScale.lean) | cfd8248a07a611997cfb5690eaecd24da81fc94e | 6c6a8e83e7a59c849833077c617c25a24949490a8c9fe27a8ffc3dd912b9e7bf | 4 |
| [PhysicalEvenFamily](XuGap/PhysicalEvenFamily.lean) | 4ddc206b930efbf0c18f54103d6cde7bfa5ebe08 | cd1b3ee62fbded54c08259dad7b5524e74308f209e2c172201e7fbafd1a295c1 | 1 |
| [PhysicalInterior](XuGap/PhysicalInterior.lean) | aaa05b5a6a5856fe83257a97f7bd029706970233 | f46c8f82625fb02838cfe747b583e4a55fc7156ba64540f124d411b6286f7eb9 | 1 |
| [PhysicalOddFamily](XuGap/PhysicalOddFamily.lean) | 08dd5c7b50e80cf068b36f2877809b994bf97cb1 | f7a789cf701bb0c5324081c5bd3ceaad847e81386bf25286d0f44ead7c8de8a9 | 1 |
| [PhysicalTimelike](XuGap/PhysicalTimelike.lean) | a4fd59eea106fb721e6c7a68da263bbc69a99323 | b37ee1b0d6e7c5d6e5a68970b06e90dd844ca167070973a0ed1c412e3a6ddc54 | 3 |
| [PolarAlgebra](XuGap/PolarAlgebra.lean) | 7a2d83a301ef9a6d1b75315bba88f93df62bb195 | 2c60e57ff508367cacb7af2603cd9e17c9e5dc89a34e437f180cd8703cf697d0 | 6 |
| [PolarCost](XuGap/PolarCost.lean) | af9f1ebd3e5ecc06788176ea06ffcc37589f9a68 | d22605a76f0bc1b66f65cc7b138bc1e4c9b469c407ea097976cabafb7387c01f | 4 |
| [PolarVariation](XuGap/PolarVariation.lean) | 2cac8bf21c478a1909e8a5e4cdbf453166d4ba9f | 56c2769aad7ba25d1350868535ec76428344b7ee4e609f8fd2de02cee70d0142 | 6 |
| [RotationChoice](XuGap/RotationChoice.lean) | 195aa3a711d065dbe1d3bc07d251ced58e34b59a | c95b49844df6e3fc82f2dac421cb56ae3e944ecf77d96b6032b31e4f797a2f5f | 2 |
| [RotationClosed](XuGap/RotationClosed.lean) | d087a6f0af44426166837b6c1f17a8e350c1f90c | 52fa437d10622c23df713f47e7acfebac28b9974fd0e17262807487b0b9d1b4b | 5 |
| [RotationColumn](XuGap/RotationColumn.lean) | f810d1d8f3cfb43f4ca998e52f57098f3ff1ebdb | aa66fee77863f18e5ec2baef05d15019e6c7e7a62d60a0b8cc017ff4e799380a | 3 |
| [RotationGrade](XuGap/RotationGrade.lean) | 57aaa94997185beb818685082801c5b28f2418f4 | 58494074c942f746d0bdf7ad9956b9dd870ba3bd885db6d5e29a71572dd90487 | 4 |
| [RotationLocal](XuGap/RotationLocal.lean) | a010912cab71a4c6fba761c455eef6fb28c0b9db | 9d0a037e1cdad9941154b5d02595f47e00d4393865716a87a1e82bf9455c7b68 | 4 |
| [RotationModel](XuGap/RotationModel.lean) | a295f51accd41d3cc783ed9dc3078d51a570b618 | ff0e264ffa76c07d970c3ba0ee2e113827b89c70e169d442abcd65c34800e395 | 7 |
| [RotationNeighborhood](XuGap/RotationNeighborhood.lean) | d321cec15f4c5866a68d9a5b0db68400b8ef39e3 | 42d7935347184097c6eecab30a45953c7fbd8963b54f1b27226a317b7e4fb68a | 3 |
| [RotationPoint](XuGap/RotationPoint.lean) | 7850f4c4473fb183259455b65d24ce06f08da1e8 | 5c6a4e6e5c6e8c424194fabeaf50ff805932772131ebae23fbfa38ad56a24a3f | 6 |
| [RotationSeries](XuGap/RotationSeries.lean) | 8b7390ae100dbaa805d9d2265ef896203d761bd2 | 2da675e21ae94538c94425a8d41306c38cb12ae99766ba2e56a90a70316d9f0d | 3 |
| [RotationSmear](XuGap/RotationSmear.lean) | 1a5b896f5ef0c96b45f74640e55e67f3b4d8f95f | 76b356f696605ce65f83b80b88678aebb320e775d152da810ad8a334584dcdd5 | 4 |
| [RotationVacuum](XuGap/RotationVacuum.lean) | c40c5a8629539a90f54a6693c98a19718ddd55db | 9307eb12acbdace5ee2feba61fc718d98431a9dab9d891a2b38ae24bb8545b8d | 3 |
| [SpatialJoint](XuGap/SpatialJoint.lean) | 3c966c32179edec64381e6396a42e6240178e32c | 3a865f8acfcb93520a7ff21c58938d4644df5c5882dc9aa81a855989101b2367 | 2 |
| [VacuumCoordinate](XuGap/VacuumCoordinate.lean) | ff7c3fe91ecd2e0abe7cc0c1e4075cff6a413257 | 68d3f74f0be4f9b6e9b6c366006c65ec2bd663d41e9ca8d84151d5a60bf51eae | 1 |

| Direct predecessor | Unchanged Git blob |
|---|---|
| [ApartRegions](XuGap/ApartRegions.lean) | c395f0d62fb0f5ac39343112878242268df9edca |
| [ContinuumSector](XuGap/ContinuumSector.lean) | aa10d39ee565ade03b4879b065db2a1c87c61502 |
| [FieldShell](XuGap/FieldShell.lean) | 5e0d4dd17a571b991f84fe5725ad4f69684e556f |
| [InteriorBands](XuGap/InteriorBands.lean) | 0424d50ee40cbe7501865259c403ff8536eb86e8 |
| [InteriorFrame](XuGap/InteriorFrame.lean) | 57ca34d3cb523039251a9177de9feccdd96d8343 |
| [LiftRecover](XuGap/LiftRecover.lean) | 46da04ea559d5a6adba12b890fab0f58c906a29e |
| [LiftVacuum](XuGap/LiftVacuum.lean) | 51839bc66eab647ccb46d8feb65b84ad9a5b6a53 |
| [LorentzSupport](XuGap/LorentzSupport.lean) | eea2991fe45f30ac40627225bd3178ef12bb5ef2 |
| [MultipletTransport](XuGap/MultipletTransport.lean) | 5406b2c7ab872a38b7899b975a56ed6088b20a38 |
| [OddBoost](XuGap/OddBoost.lean) | 8629d6d11e6c31541f470a44f2ff6fa863118f1d |
| [PhysicalLift](XuGap/PhysicalLift.lean) | 2168164c0cf23caee7f24dc7987c7f26a586b1bd |
| [PhysicalSmear](XuGap/PhysicalSmear.lean) | deeaa5132f5d6def3354e8a76608a5a926f05d20 |
| [RayMotion](XuGap/RayMotion.lean) | 0aaf846a0630abc7fd1e8e74c375f276679e2115 |
| [RestSpace](XuGap/RestSpace.lean) | 638beefbcfd5fb3f0d98a9a32853d11fce663018 |
| [SectorAssembly](XuGap/SectorAssembly.lean) | 4309a279cc179f41d133b1909ce7099fc5a46b25 |
| [ShellCharges](XuGap/ShellCharges.lean) | 943d6c917456069c192457ce23dca975d869f54e |
| [SliceSpectrum](XuGap/SliceSpectrum.lean) | 85e604454683a61ba007be756d52c06b744ab86e |
| [SpatialSpectrum](XuGap/SpatialSpectrum.lean) | aad97248228d5149d6a31bd1e63afacf944152e2 |
| [TimelikeOdd](XuGap/TimelikeOdd.lean) | dc151e90b2d6d98ac525405269aa704971f5c8e4 |
| [VacuumContinuity](XuGap/VacuumContinuity.lean) | 5fb8a5e653a336a9c4be8a8bef66f63d3ef9057e |
| [VacuumCut](XuGap/VacuumCut.lean) | 1e3b4abfe7253ea374b9cb4dd0ffb30f4bd30abb |
| [VacuumMotion](XuGap/VacuumMotion.lean) | edfde378bad2b460869c60cea61b8731535e5d89 |
| [VacuumOrbit](XuGap/VacuumOrbit.lean) | 88fd2eec5347a74a88ccbe046009f8162e1c3e8d |
| [VacuumStrict](XuGap/VacuumStrict.lean) | 776dffe9806cb436dbe1274be8a046a61bd4e9e1 |

Signed by OpenAI Codex GPT-6 /root/heat_audit, 27 December 2026, 22:54:30 UTC.
