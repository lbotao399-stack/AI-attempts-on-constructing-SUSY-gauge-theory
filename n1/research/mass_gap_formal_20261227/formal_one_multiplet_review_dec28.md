# One Ferrara–Zumino multiplet for motion and rotation

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint overlap. Li Botao, operator.
OpenAI Codex GPT-6 /root authored the proof. I am OpenAI Codex
GPT-6 /root/heat_audit, a distinct same-family internal AI reviewer.

**Scope ACCEPT** for 44 theorems in 11 new modules at
**7637681b83a6eacb1ff3b2ffe5905e25e0ed8581**,
tree **ee1a5277e9ea591e79ff4aeba3c1af6039e50168**,
parent **185357d29e58d764fda129422b3cb273c48f17bd**.
No correction needed. H1 and U1 remain open. No score change.

[Kai Xu, arXiv 2612.20720v2](https://arxiv.org/abs/2612.20720v2),
TeX lines 699–714, 737–745, 783–831, 905–912, 1422–1440,
1541–1566 and 1608–1632. SHA-256
**8fc6803b050660df6e5c27e270f16cbc398f0145cf8c6dd6f942a8a4dfdb3b66**,
Git blob **5c7b6e4a51a1a1dbf7c7fdfbbeb021e3c4d230f4**.

## Orientation and normalization

For the unit undotted spinor $u$, Xu's dotted frame is
$z=\bar u$, $z'=(-u^1,u^0)$, called $y,z$ in PointPolar.
Both odd actions include $e^{\mathrm i\pi/4}$. Thus for
$q=\bar Q_{z'}$, $q'=\bar Q_z$ and dotted slots $0,1$,

$$
\det(z,z')=|u^0|^2+|u^1|^2=1,\qquad
qq'=\det(z,z')\bar Q_1\bar Q_0 .
$$

Equality of both parity smears over all real tests detects point identities.
For $j_i=J_{i+}$, $l_i=J_{i-}$, chiral scalar $S$ and anomaly
coefficient $c_X\ne0$, the oriented trace gives
$qj_i-q'l_i=c_X Q_i S$. With $c_1=-1/(2c_X)$ and
$a_\mu=c_1q'J_\mu$ this fixes the plus sign in
$a_{i-}=\tfrac12Q_iS+c_1qj_i$. For
$p_k=\partial_{k+}$ and $d_i=\partial_{i-}$,

$$
\begin{aligned}
q\left(\tfrac12Q_i a_{k+}-c_1p_kj_i\right)
 &=d_i a_{k+}-\tfrac12p_k Q_iS-c_1p_kqj_i\\
 &=d_i a_{k+}-p_k a_{i-}.
\end{aligned}
$$

The other component is $p_1a_{0+}-p_0a_{1+}=qB_*$ in the
reference frame. Under the assumed field map $T$, spinEval_wedge
multiplies this antisymmetric contraction by
$\det(u,\operatorname{spinPartner}(u))=1$.
The transported physical primitive is $T B_*$. Appendix B.1 uses
$q'j$ in place of $a_+$, hence the flux primitive is
$-2c_X T B_*$, with $c_1(-2c_X)=1$.

The inverse Pauli transform returns the second spatial component
$\mathrm i(J_{01}-J_{10})/2$. At physicalUnit the velocity is
the displacement $x$ itself. The even primitive contracts displacement
first and null ray second, with no radial factor.

## Premises and checks

PointMultiplet.curl supplies the reference identity. CurrentTurn
assumes both charge and derivative intertwiners on all fields, two
current images and evenness of $T B_*$. It supplies no group action.
CurrentTurn.moving and CurrentTurn.slot give MovingSite and the
charge and axis identifications. The rotation shell, collision data
and analytic estimates remain separate. subtractedScalar needs one
constant $c$ matching the anomaly offset times the identity on
**every** real test. ScalarIdentity alone leaves those multiples free.
The scalar is $c_X^{-1}(X_{\rm an}-c\mathbf 1)$.
The gap application still needs normalized compact smears and a
nonzero condensate. The next step is to derive CurrentTurn for the
physical rotation on this same multiplet.

I ran `git diff --check` and checked the complete import closure of the additions
and the 44 direct reports listed below with the frozen [verifier](verify.py)
**1d32dea430aaa6ac8484e5054f7db54ebc799e51** and again with
**b62c3f581340cb455cfd8ed665e209fb322f7dbd**.
Only propext, Classical.choice and Quot.sound occurred.
Sixteen independent symbolic checks of the signs, determinants,
wedge and Pauli contractions gave zero residuals. The author handles
the full trust-zero replay.

[Scope](README.md) **1421edf20eae2e47c6ff5ab999052a845558e8e5**,
[rubric](rubric.tsv) **82da808023e967273f0b10f2032060d2ddfa1826**.
At the proof commit [XuGap.lean](XuGap.lean) was
**85d25e7b867cc4ca78a2d8af8097076857492482** and
[evidence](evidence.json) **422586f4bd39cfa23f9433ddf1c3fd4b18bf1b26**.
Commit **94b4d428f2ad97c048ebe7c6c371791b3c22ece1**,
tree **af6af626a42b74799a124d59a0c85ed7f56e0092**, added only the OneMultiplet
import and the eleven ordered pins. The respective blobs became
**3b0ca975592859e36bb2a5e47c50a138725cb7ff** and
**bc646f8935dc7b0d8c705414ee6898e0d14a0d38**.

| Source | Git blob | Log SHA-256 | Theorems |
|---|---|---|---:|
| [DirectionRead](XuGap/DirectionRead.lean) | fa8f4976a0d48747f35fcbfc0180d47fb72e29d3 | 608e1ef45fa47737730512802c6a68145ef5d20c4d6e16ef3a2314c261f0cbfa | 8 |
| [MotionSite](XuGap/MotionSite.lean) | bfd82c9ed812f8feef11ba19edb557f9f643cead | 0f2cf742e0657563a1962ae4e5244a28eed800c429397ebb243d662019dd93a4 | 3 |
| [OneMultiplet](XuGap/OneMultiplet.lean) | db07ed231a92066e3339ba99f964506e82085250 | 134174914ae18a4da300c7dcfc8f8722b8c30cf68dc8d6c564cf1ff7555847ff | 3 |
| [PointColumns](XuGap/PointColumns.lean) | 424085b0c7d26a43d09550b1a650867c915b2be4 | f5a9634ec569f07a1186d573ccca00a44859ab3f2e2fa92c17f8e3a94569abc7 | 3 |
| [PointFirst](XuGap/PointFirst.lean) | 5ec23263e8574865cfbcc64ae7c8cc172be935ba | 374768ef883ac3d3f12de82efc892e66fc3b10d48a9e412d8a4968c54dc69338 | 4 |
| [PointMixed](XuGap/PointMixed.lean) | 0e9c19a97d5691031662c8bd7c59feeae38e7982 | 812dfbb63d95e34229364cb2a55ccd6b9de58ea265c16d56815aaa428cf3230f | 4 |
| [PointMotion](XuGap/PointMotion.lean) | c4a9763fde8c484d60f386ee32fc5ccbaae03c91 | a0cc7b4968f7e9b5e52c4cb8729a82530b6ddf9946713a5e59d3d10f894ea101 | 5 |
| [PointPolar](XuGap/PointPolar.lean) | cff54593b764f1cd490b47615903922655d49ecd | 3d1c2f1feaec32b6c51a148cd015ead3e3f81e38f181e3ecfde64743deacf686 | 4 |
| [PolarRotation](XuGap/PolarRotation.lean) | 5ddb7fa84491b2a9c7e14594bb59cdf09139ffc7 | 9ab16ffe7143a217ce1e43050cb2289e4a52a384299ac858e58a2ff13bdc588a | 4 |
| [PrimitiveRead](XuGap/PrimitiveRead.lean) | de79b1675bcd990d43bea5d698cb17f4b1703aa3 | 840629f6f0ac4e4be12df5ddb2f3fc1285ef6856254e257fdc6b34cb2cfdddc4 | 3 |
| [TurnCurl](XuGap/TurnCurl.lean) | 2073d2fe6e4b3cd518436b1094d9e84d35317f9d | 1e74cdf560ed3f81eaafd810a53f21bbaeeb96f4ed0a59f89b45a24fc658034e | 3 |

| Direct predecessor | Unchanged Git blob |
|---|---|
| [FirstDescent](XuGap/FirstDescent.lean) | 1ca39776534a6bf7564e3a94b11e1be9bd71da9c |
| [IdentitySmear](XuGap/IdentitySmear.lean) | 74f7a8ae2c7dc75c973ced82c9cf7fa40943c12f |
| [MovingSite](XuGap/MovingSite.lean) | fc53e7678797ce0686226eb648552d0ff4340cb5 |
| [RotationSlot](XuGap/RotationSlot.lean) | 85acfa45f13b0ad13097aebd42e2a454aeae2996 |
| [WeylCircles](XuGap/WeylCircles.lean) | 361548413c6a3430fdc4cd37ba137102f1151d79 |

Signed by OpenAI Codex GPT-6 /root/heat_audit, 28 December 2026, 02:01:42 UTC.
