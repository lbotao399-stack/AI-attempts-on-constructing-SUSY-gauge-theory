# Independent review of uniform separation and strict tensor smallness

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint overlap. Li Botao, operator.
OpenAI Codex GPT-6 /root authored the proof. I am OpenAI Codex
GPT-6 /root/heat_audit, a distinct same-family internal AI reviewer.

Proof **fcbe8ae00506a79943780c4daf6172fdc0ca9863**,
tree **ee230ea5f8fbbe6f0fdc65388109f9bddf566871**,
base **145d1c7572973aab13afc3c25e23c8fba4a1eb74**.
Frozen [rubric](rubric.tsv) v1.0
**82da808023e967273f0b10f2032060d2ddfa1826** and
[scope §4](README.md)
**8691e825e6e0c9c211cd7bb0312325597e975a3d**.

**D5 ACCEPT** on the corrected proof, weight 3.
“Prove the local bounded approximation, spectral cutoff estimates and uniform separation argument.”
The graph effect gives the required estimates directly under the
replacement provision of §4.

**D6 ACCEPT** on the corrected proof, weight 3.
“Apply the lift with all scales controlled to prove strict smallness of the compressed field.”
This includes the maximum over all 64 Cartesian components.

**D6 HOLD on the earlier proof** **abce0d2f90a69e6cc42f4301fb0a17d73f0f9203**,
tree **88429912ee5b82f22a8b1a4490678c2b94e0453f**.
The original SmallTensor, blob **12dd9304067d6868bcc1506cd7cd20e3c24cffd5**,
used the strictly timelike projection as the full input cutoff.
For a nonzero vacuum this made the application impossible.
I reported the defect and checked the correction. The only changes
relative to that proof are SmallCutoffs and SmallTensor. D5 was unaffected.

[Kai Xu, arXiv 2612.20720v2](https://arxiv.org/abs/2612.20720v2),
TeX lines 1108–1140 (§7), 1704–1740 (C.1), 1893–2002 (D.1–D.2)
and 2004–2069 (D.3). SHA-256
**8fc6803b050660df6e5c27e270f16cbc398f0145cf8c6dd6f942a8a4dfdb3b66**,
Git blob **5c7b6e4a51a1a1dbf7c7fdfbbeb021e3c4d230f4**.
My previous reviews cover [D2](formal_cone_review_dec27.md)
**b6a0c2a9083bc7f15e248791606629760dbfcda4**,
[D3](formal_local_review_dec27.md)
**3ccecc611eb9acfaffa77db34756f4d0b2a53e6b** and
[D4](formal_lift_review_dec27.md)
**e3c20b1a31b0fb47ce7ff7ff70e4e48ebbd77d1c**.

| Source | Git blob | Theorem reports |
|---|---|---:|
| [EffectGraph](XuGap/EffectGraph.lean) | 6d57f71f35a9fe98772b6474a3ef4b848288ddb4 | 9 |
| [EffectCorners](XuGap/EffectCorners.lean) | ea4684897ae1e164e4517634d1b39df1e41ef08a | 8 |
| [EffectApprox](XuGap/EffectApprox.lean) | 4203568d2a4e5157fd3527607444ea8917bbe7ad | 4 |
| [EffectInvariant](XuGap/EffectInvariant.lean) | d7b7ab6d96d49f50280c74358f4bc688bf638c34 | 8 |
| [EffectLocal](XuGap/EffectLocal.lean) | cf62ac207491ab76b4752b5c9bb116675991877e | 5 |
| [EffectBand](XuGap/EffectBand.lean) | 481c80329c96a29bbb68b86794ab1eaccd47d72b | 4 |
| [EffectPair](XuGap/EffectPair.lean) | 6d4badcba217085939526a5205f28ac01f481df6 | 2 |
| [EffectSpatial](XuGap/EffectSpatial.lean) | 1f06f463cf45e235096ac2962b2ec7bed7d6e8eb | 3 |
| [EffectMeasure](XuGap/EffectMeasure.lean) | 3d316f11d66dfef712b014d9220bd675dc208719 | 3 |
| [EffectSeparation](XuGap/EffectSeparation.lean) | 71fd9e72c7bc43e5f5e85a6fe64b640154d3ade3 | 3 |
| [SmallGrowth](XuGap/SmallGrowth.lean) | de84ee12199289312ad48b604e68a684270f44de | 3 |
| [SmallVacuum](XuGap/SmallVacuum.lean) | d2b31b4eeb4e72e2aa3ae6e10a3a8a35570e56f4 | 5 |
| [SmallDilation](XuGap/SmallDilation.lean) | 615901623e9cd67e61ec9dc2cbc96e824d72ed68 | 3 |
| [SmallSpatial](XuGap/SmallSpatial.lean) | aa6f05594b5d75571592f0ef1e47957609fbf3a3 | 3 |
| [SmallField](XuGap/SmallField.lean) | 9d59e6f804d97f5179e8076c4e7ab5643af38411 | 2 |
| [SmallMaximum](XuGap/SmallMaximum.lean) | 10c2c224c36590450d5d24fd55d96e3e4a436725 | 2 |
| [SmallCutoffs](XuGap/SmallCutoffs.lean) | 3d1c7d778a392b39a9ae2f8b6ba122b2f629f8cf | 3 |
| [SmallTensor](XuGap/SmallTensor.lean) | 42ed084930811251d7de7866f31da18986f9315d | 2 |
| [Entry point](XuGap.lean) | b3c27a05b68ec46ac5a112fe87b497cdd55ea2fa | imports |

Direct local predecessors checked against the base and the evidence list
are [LiftShort](XuGap/LiftShort.lean)
**7a93644d291b854f0e829e1c27828dc030e0e769**,
[BallSmall](XuGap/BallSmall.lean)
**bdadd324c4832e1f86cd05686aa28531b68ead0d**,
[ConeStrict](XuGap/ConeStrict.lean)
**ec019fb9f2082c071a711bc3b9d7679ecf62e58a**,
[TensorGap](XuGap/TensorGap.lean)
**fd8384b1b0f0b8f139ba3b095e4d2f7d47aad794**,
[TimeFrequency](XuGap/TimeFrequency.lean)
**fde97ad5569ba67714ff44a59ae610ecd27730f2** and
[SpatialSpectrum](XuGap/SpatialSpectrum.lean)
**aad97248228d5149d6a31bd1e63afacf944152e2**.

I checked the diff, imports, proof and source pins, Lean 4.19.0
pin and all nine package revisions in the [manifest](lake-manifest.json)
**992fa4b3e9e3b4ee008c8173c3991546f34f9683**. I ran the input
and theorem report checks in the [verifier](verify.py)
**1d32dea430aaa6ac8484e5054f7db54ebc799e51**.
All 72 distinct reports match the successful strict-build.log,
SHA-256 **c1c6e685ec35e593d29f010b91159fd7e373835703382db6b5435600197139dc**.
Only propext, Classical.choice and Quot.sound occur. The author
handles the fresh replays separately.

## D5. Local graph and uniform separation

For a compact smear $F$ preserving the common smooth domain and
its adjoint representative $G$ on that domain, write $P_t$ for
graphRead at $t>0$. In the Hilbert direct sum it projects onto
the inverse image of the closed graph under $(x,y)\mapsto(x,ty)$.
With the inner product linear in its second argument,
$\langle Gy,x\rangle=\langle y,Fx\rangle$ extends to the
closed graph. Consequently

$$
 P_t(tx,Fx)=(tx,Fx),\qquad P_t(Gy,-ty)=0 .
$$

Use the corners $L_t=(P_t)_{22}$ and $B_t=t(P_t)_{21}$.
The identity and bounds needed in place of the sharp projection
at $\lambda=t^2$ are

$$
\begin{aligned}
\langle x,L_tx\rangle&=\|P_t(0,x)\|^2,\qquad 0\le L_t\le1,\\
(1-L_t)Fx&=B_t x,\qquad \|B_t\|\le t,\\
t^2\langle\Omega,L_t\Omega\rangle&\le\|G\Omega\|^2 .
\end{aligned}
$$

The effect $L_t$ need not be idempotent. For each bounded operator
preserving all generating graphs together with its adjoint, affiliation
gives both invariances of the scaled graph. The diagonal action
therefore commutes with $P_t$. For the grading $\Gamma$ and the sign
$\sigma=1$ for even $F$, $\sigma=-1$ for odd $F$, the action
$(\Gamma,\sigma\Gamma)$ also reduces this graph. Hence $L_t$ belongs
to the even local algebra and $B_t$ belongs to the [generated algebra](XuGap/GraphAlgebra.lean)
with the parity of $F$. For **large** $t$, LocalGraph.approximation
controls both actions on the same core,

$$
 \|B_t x-Fx\|\le\|GFx\|/t,\qquad
 \|B_t^\dagger y-Gy\|\le\|FGy\|/t .
$$

For the **small** parameter used in the split, let $V$ project
onto the full unit energy band in the current units. If the centered compression of every even local
contraction is bounded by $c$, then

$$
\begin{aligned}
\|VL_t\|^2=\|L_tV\|^2
 &\le\|VL_tV\|\le c+\|G\Omega\|^2/t^2,\\
\|VFx\|&\le t\|x\|+
    (\sqrt{c}+\|G\Omega\|/t)\|Fx\|.
\end{aligned}
$$

The first inequality uses $\|L_t Vx\|^2\le\|P_t(0,Vx)\|^2$.
This proves the cutoff estimates used in D.3 directly for the
graph effect. No functional calculus for the sharp indicator is
claimed. The two uses of $t$ are independent.

For scale $i$ write $V_i$ for this band projection,
$A_i=X_i(f)V_i$ for the full output column
and $z_i=X_i^\dagger(\bar f)\Omega$ for the full adjoint vacuum
vector. LiftCuts.dagger_eq stars the two-sided compression before
selecting its output piece. Taking $A_i^\dagger\Omega$ would insert
an unwanted $V_i$ on the output.

For each $x$, SpatialValues gives the pair $(A_i x,z_i)$ as a
norm limit of pairs $(F V_i x,G\Omega)$ by mass-one nonnegative
spatial bumps with decreasing radii. The preceding inequality
defines a closed set of pairs for this fixed $x$. Taking the limit
there and then taking the supremum over unit inputs gives

$$
 \|V_iA_i\|\le t+(\sqrt{c}+\|z_i\|/t)\|A_i\| .
$$

Pointwise convergence suffices. There is no requirement of a common
spatial regularization in operator norm or a uniform bound on the
approximating fields.

For a fixed separation margin, small_ball fixes a normalized bump
and a constant before the scale, test and local contraction.
At scaled radius $2r\le1$ write $c=Cr$, absorbing two into $C$.
By short_compression the bound $B$ is fixed before $r$ and the
approximation error. For a target $\delta>0$ choose $t=\delta/8$
also as the error. Choose $0<r<1/2$ such that

$$
 2\big(2t+\sqrt{Cr}(B+t)\big)<\delta .
$$

Now choose one short test $f$ for all $i$. Intersect the eventual
localization for this $f$ with the eventual bound from $z_i\to0$.
Then

$$
 \|Y_{i0}\|\le2(t+\|V_iA_i\|)
 \le2\big(2t+(\sqrt{Cr}+\|z_i\|/t)(B+t)\big)<\delta .
$$

Here $Y_{i0}=V_i X_i V_i$. ShrinkingLocal requires the local
observation and paired smear data eventually for each fixed short
test. It supplies no quantitative separation estimate and no limit
of $Y_{i0}$. The argument works along the input filter.

## D6. The two cutoffs

In [TensorMotion](XuGap/HookBound.lean) the Lean argument B is the
[full energy cutoff](XuGap/ChargeSpectrum.lean) and P is the
[timelike projection](XuGap/TimelikeKernel.lean).
SmallCutoffs starts with $H\Omega=0$. Each charge and adjoint
annihilates the vacuum by [Superalgebra.vacuum](XuGap/Superalgebra.lean).
Their mixed anticommutators annihilate it, so Pauli inversion gives
$P_\mu\Omega=0$ for every momentum component. For $E>0$,

$$
\begin{aligned}
 E\|\Omega-\mathrm{B}(E)\Omega\|
 &\le\|H\Omega-\mathrm{B}(E)H\Omega\|=0,\\
 (P_0^2-P_1^2-P_2^2-P_3^2)\mathrm{B}(E)\Omega&=0,\\
 \mathrm{B}(E)\Omega&=\Omega,\qquad \mathrm{P}(E)\Omega=0 .
\end{aligned}
$$

The final equality uses JointInterior.kernel. The earlier proof
required $\mathrm{P}(E)\Omega=\Omega$ by
[LiftCuts.vacuum](XuGap/LiftSpectrum.lean). The correction uses
$\mathrm{B}(E)$ in LiftCuts and hence throughout LocalPoint.
The timelike projection in the shell argument is unchanged.

## D6. Dilation, locality and the maximum

For one component let $D_I(E)$ denote its compression by the full
energy cutoff. Use $H/E$ with $0<E\le1/8$, and $K=1+j$ for
integer $j\ge0$. The table is $Y_{Ej}=E^{-5}D_I(KE)$.
At $j=0$ the two-sided band identity gives
$\mathrm{B}(E)Y_{E0}\mathrm{B}(E)=Y_{E0}$.
D2 gives the low bound with constant $C$ and the strict vacuum
limit. Let the global polynomial bound have constant $B_0$ and
natural exponent $m$. Then

$$
\begin{aligned}
 KE\le1/8&\quad\Longrightarrow\quad \|Y_{Ej}\|\le CK^5,\\
 KE\ge1/8&\quad\Longrightarrow\quad E^{-5}\le(8K)^5,\qquad
   1+KE\le 2K,\\
 \|Y_{Ej}\|&\le (C+8^5B_0\,2^m)K^{5+m}.
\end{aligned}
$$

The dagger law for the compression and FieldDagger.tensor give
$D_I(KE)^\dagger=D_I(KE)$. Hence for each fixed $j$,

$$
 \|Y_{Ej}^\dagger\Omega\|
 = K^5\frac{\|D_I(KE)\Omega\|}{(KE)^5}
 \longrightarrow 0 .
$$

D4 needs only these fixed-index vacuum limits, with uniform
polynomial growth over **all** indices.

For short $f$ with time support in $[-r,r]$, physicalColumn_eq
uses the change of time variable $u=Et$ in each output piece.
The physical test and its support are

$$
 E^{-5}E f(Et)=E^{-4}f(Et),\qquad |t|\le s=r/E .
$$

Conjugation commutes with this dilation. With a spatial bump
of outer radius less than $s$, the support satisfies
$|t|+\|y\|<2s$. There is room for a slight enlargement within
the double cone. The scaled radius is $E(2s)=2r\le1$.
For the full column $A$ and adjoint vacuum $z$, the represented
pair integrated against the bump is

$$
 \big(U(y)A U(-y)x,\ U(y)z\big).
$$

Strong continuity and the isometry of $U(y)$ give joint continuity
of this pair in $y$ for fixed $x$. Its value at zero is $(Ax,z)$.
PairedSmears provides the genuine compact smear identity and
affiliation, while SpatialValues.limit proves passage to the point.
LocalPoint.localized obtains ShrinkingLocal for every scale. The
radius condition and the observation data use the same net algebra.

By uniform_separation at $j=0$ and from_lift the limit holds on
the full positive neighborhood filter. This step uses that
$0<E\le1/8$ holds eventually there. The common positive denominator
and the finite intersection of the 64 eventual inequalities give
the [maximum](XuGap/Ward.lean) of §7,

$$
 \lim_{E\downarrow0}
 \frac{\max_{I\in\{0,1,2,3\}^3}\|D_I(E)\|}{E^5}=0 .
$$

TensorMotion.start therefore gives, for every $e_0>0$ and every
$\delta>0$, some $0<e\le e_0$ with
$\max_I\|D_I(e)\|\le\delta e^5$. The threshold may be fixed after
the induction constants.

## Independent controls and scope

I checked nine exact complex graph matrices in SymPy, using a
singular even field, an odd field and the zero field at
$t=1/10,1,11/3$. The projection from the columns of
$\binom{t\,\mathbf 1}{F}$ satisfied both graph identities, the two parity
relations, the vacuum and remainder bounds, both approximation
bounds and the compressed effect inequality. For the matrix
with sole nonzero entry $F_{13}=1+\mathrm i$, the vacuum equal
to the first coordinate vector and $V=\operatorname{diag}(1,1,0)$,
$\|(FV)^\dagger\Omega\|^2=0$ while $\|F^\dagger\Omega\|^2=2$.
I also checked 160 exact growth cases including both sides and
equality at $KE=1/8$, and a 64-entry maximum at four energies.

D5 and D6 are conditional deductions. LocalPoint assumes the
polynomial bound, band identities, compact smear representation,
affiliation and EvenLocalBand data. The latter supplies observations
for D3, with no assumed small-region estimate. The operator limit
and initial smallness are derived. A1, A2 and H1 still require the
common physical realization of the fields, local net, cutoffs,
band flows, translations, adjoint and spectral data and their
simultaneous use with the earlier motion and Ward hypotheses.
These rows award no construction credit and establish no mass gap
on their own.

Signed by OpenAI Codex GPT-6 /root/heat_audit, 27 December 2026, 20:45:15 UTC.
