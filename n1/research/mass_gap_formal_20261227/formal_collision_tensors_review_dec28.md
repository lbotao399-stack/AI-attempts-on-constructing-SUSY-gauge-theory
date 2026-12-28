# The common collision tensor and its higher dotted components

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint overlap. Li Botao, operator.
OpenAI Codex GPT-6 /root authored the proof. I am OpenAI Codex
GPT-6 /root/heat_audit, a distinct same-family internal AI reviewer.

**Scope ACCEPT** for the conditional deductions in 84 theorems across
19 modules at **8f13003ae5bf2e5b6abcdce30149853fe22e251f**,
tree **6a552768ed713147a5eb078f2ee722b0f712502b**,
parent **62439bf58bcc0a090264181ccccdf3113c6e2030**.
No correction needed. H1 and U1 remain open. No score change.

[Kai Xu, arXiv 2612.20720v2](https://arxiv.org/abs/2612.20720v2),
TeX lines 151–165, 701–713, 799–848, 860–876, 890–919,
1180–1213, 1539–1605, 1634–1702 and 1786–1801.
SHA-256 **8fc6803b050660df6e5c27e270f16cbc398f0145cf8c6dd6f942a8a4dfdb3b66**,
Git blob **5c7b6e4a51a1a1dbf7c7fdfbbeb021e3c4d230f4**.

## Boost signs and the charge

For unit spinor $u$ and partner $u'=(-\bar u^1,\bar u^0)$,
the rotation $r$ sends $u,u'$ to the spin basis. The longitudinal lift $g$ at rapidity $t$
has spin matrix $\operatorname{diag}(e^{-t/2},e^{t/2})$. The adapted
lift and the laboratory lift satisfy

$$
(gr)(r^{-1}g^{-1}r)=r.
$$

The second factor acts on the dotted frame $z=\bar u$ and its
determinant-one partner $z'$ with eigenvalues $e^{t/2},e^{-t/2}$.
For its field action $A(t)$ and $q=\bar Q_{z'}$ in Xu's descent phase,

$$
q A(t)=e^{t/2}A(t)q,\qquad
A(t)\partial_n=e^t\partial_n A(t),\qquad n=uz.
$$

The finite spin polynomial hypothesis on every point field makes
the action factor through the spin matrix. This gives the subgroup
law on fields despite the choice of lifts. After grouping equal
weights, the elimination step for weight $j$ multiplies each
exponential of weight $k$ by $e^k-e^j$ since

$$
e^{(t+1)k}-e^j e^{tk}=(e^k-e^j)e^{tk}.
$$

The multiplier vanishes precisely for $k=j$.
The lift of $-1$ acts as an involution and
anticommutes with both charges. Its two physical parity implications
are explicit statistics hypotheses.

## Mean, Cartan rotation and primitive

For a tested diagonal action $e^{a\zeta}f(\bar\zeta)$ with $f$
complex differentiable at zero, the left derivative is

$$
\frac{a f(0)+f'(0)-\mathrm i\big(\mathrm i a f(0)-\mathrm i f'(0)\big)}{2}
=a f(0).
$$

The tensor on the mean has one undotted slot and two dotted slots.
Taking the common finite part preserves covariance by linearity.
The rotated primitive $Y$ has only dotted dependence. Consequently
the two components of $U_{0,\alpha z}$ and $\partial_{\alpha z}Y$
have matching left eigenvalues $1/2,-1/2$ under the assumed shell
Cartan identification. The proof differentiates scalar tests of
finite tensors without requiring a differentiable choice of lifts.

For vacuum value $v$, the tested scalar relation fixes the scalar
finite part $\Phi_0$ on all separating probes. The source and target
maps intertwine the charge. The target and the rotated action
fix the charge image, giving $\Phi_0-v^2\mathbf 1=qY$ after rotation.
Stationarity of the identity and the tested first descent give

$$
q(U_{0,\alpha z}-\partial_{\alpha z}Y)
=\partial_{\alpha z}\Phi_0-\partial_{\alpha z}(\Phi_0-v^2\mathbf 1)=0.
$$

The rotation Ward identity and the closed image of the fixed finite
truncation give exactness componentwise. After contraction, the mean
and the derivative of $Y$ are odd of weight $3/2$. The charge lowers
weight by $1/2$. Selecting weight two and even parity therefore retains
the same charge image. CommonCollision.primitive proves the contracted
point identity with an even weight-two primitive. It makes no separate
claim about the full Lorentz type of that primitive.

## Dotted powers

For the higher dotted tensor of degree $2k+3$, slot $i$ carries
$(z^0)^{2k+3-i}(z^1)^i$. Thus

$$
\frac{2k+3}{2}-(k+1)=\frac12,\qquad
(-1)^{2k+3}=-1,\qquad
\frac{2k+3}{2}=k+\frac32.
$$

The middle slot gives the primitive's weight. The extremal weight
gives the estimate. Polarized powers span the tensor and its image
is stable under the rotating lift. Hence dotted_high supplies
dottedTerm for the rotated middle component. The imported odd_terms
uses the finite decomposition of the chosen primitive. No bound
uniform over an infinite spin tower is required.

## Scope and non-vacuity

The theorem chooses one CommonCollision, gradient, finite part and
pair of Wilson columns **per unit spatial direction** $w$, before
quantifying over its transverse rays. The same point multiplet,
spin action and nonzero scalar vacuum value $v$ serve all directions.
The shell uses the physical curl tensor with its factor $-2c_X$.

CommonCollision.scalar assumes the reference relation on separated
tests. Its scalar word is abstract. The descendant matching on cuts
does not identify this word independently as the Euclidean mean
of the product of two physical scalars. In particular, shifting a
scalar by a constant leaves its derivative unchanged. The scalar relation alone
allows $qY=0$ even when $v\ne0$. The dotted projection data, tensor realizations,
tested mean descent, shell Ward identities and truncation, Cartan
identification, angular motion and stabilizer, matching and weighted
Wilson expansions still require witnesses in the same theory.

For an algebraic check I used two scalar slots $\mathbf 1,X$,
a dotted doublet and a symmetric cubic. The charge with spinor $y$
sends a doublet $x$ to $\det(x,y)X$ and kills the other slots.
The source keeps the first doublet slot and cubic slot $i=1$.
The target keeps $X$. With $y$ the second basis spinor the
sum of these two retained unit vectors has charge image $X$ and
a nonzero cubic component. This checks these projection and
weight conditions alone. It supplies no physical realization.

Given the continuum sector, chart, spin and charge laws, normalized
identity, scalar, CapLift, real tests, adjoint and stress identities,
stress matching, both locality hypotheses and the stress system,
the corollary invokes gap_of_laboratory. One positive cutoff gives
zero compressed energy, the vacuum line as cutoff range and the
invariant mass inequality on all nonzero joint support in that sector.
Realizing the stated continuum inputs and establishing the common
short-distance data remain open.

## Frozen checks

I ran `git diff --check` and used the frozen
[verify.py](verify.py) **3f3b6fea244e41ae3c2e421423048e824e80b66d**
with `python3 -I -B` to check the direct reports and source pins.
Only propext, Classical.choice and Quot.sound occurred. All 899
integrated proof pins match both revisions, including 897 XuGap
modules. The umbrella and new import order match. All nine package
revisions match the manifest. The author handles the clean trust-zero
replay. My separate symbolic checks gave 80 zero residuals, five
nonzero polarization determinants for degrees $1,3,5,7,9$ and
13 identities in the finite dotted example.

[Scope](README.md) **ed92ed3bee0704ae2972b99e60dd44592c013724**,
[rubric](rubric.tsv) **a36c5c6a2a384aa23063c272dc9dca9d57bed253**.
XuGap subtree **9b59e4227b97794d2266156acbeb3b661014b320**.

| Direct predecessor | Git blob |
|---|---|
| [TransverseCircle](XuGap/TransverseCircle.lean) | 6dd24b6d596506077308333dce768e4249625f42 |

Commit **84727bf298706c22963c59b5eea5fbfa4a93e084**,
tree **e1922d85344f1f4bf49e9c325480b6d9b6633991**, added the
GapFromCollisionTensors import and nineteen ordered pins, and
updated the research index file count from 942 to 961.

| File | Proof blob | Integration blob |
|---|---|---|
| [XuGap.lean](XuGap.lean) | 64a36fc280efa8352da74374ded24db90762f4c8 | 7f8784a6f1b036176985ea1da00905463a5b518a |
| [evidence](evidence.json) | 695e04bde17a1f494bab9842da1e05d3e412839f | 12be8c289895427e5b7046c6582981f6e8df2c8f |
| Research index | 0ce7a967b0b3082bfdbf871877e73ad3a98b55c9 | 1b97ea28d9ea224bc2d93dee13b2dd91b27109d7 |

| Source | Git blob | Log SHA-256 | Theorems |
|---|---|---|---:|
| [CartanDerivative](XuGap/CartanDerivative.lean) | 003b59fb1529fb2c783becb36091092b0168a69e | c98d521b646bbce19ada09f919a8734923b759a3d02a9a746549f65bd6c1f826 | 5 |
| [CommonCollision](XuGap/CommonCollision.lean) | 7aafd3ef18ee94a955e10314b9b015fec5bdd062 | a92795fff2ee34b153305134437d8c184f04a0b89b0151e4efc0fd23d793e300 | 2 |
| [DottedOddBound](XuGap/DottedOddBound.lean) | 57bbfd134df630f635dbf3e42185c0b5c79821d5 | 2524c9813f11607e25e2667a843fd7418d6ae786af130e8b1380642bb6f4c3b4 | 5 |
| [DottedOrbit](XuGap/DottedOrbit.lean) | 6c4bb415fad314592dd4e7b359cd43a469ae382e | 157a58f7a773fd0bc46a985cef352ac9ed4647ca73f1bc69ee7bf923dc963c67 | 6 |
| [DottedSlotWeights](XuGap/DottedSlotWeights.lean) | 35e33147c32897054bd48e3f2695c935165edfe6 | 620d61342f2537d594035875e9f4180c328c3b2765880751b11402e8995d9542 | 5 |
| [DottedTensorLaw](XuGap/DottedTensorLaw.lean) | e8e3add62048a388b352306e4275037f7469a9f6 | abd597339aa7c475e14ded688e956f424878eba4d322d76fa2e67cd9f92849b7 | 6 |
| [FiniteSpinOrbit](XuGap/FiniteSpinOrbit.lean) | c943c32d2a48db675ff325a27b1f82c0e0026678 | aa7d6ece2a453cf8fd59cc27e9340cd5d768d4260ad5ecced82b23ffb7678431 | 4 |
| [GapFromCollisionTensors](XuGap/GapFromCollisionTensors.lean) | 46ea3d8f88d1c2da5603f9a645e9d4c09101a1a1 | 4ec546ab5eac0ef248c5424081f22b45e153ff51738ba640c1d1f75ace5ea744 | 1 |
| [LeftCartan](XuGap/LeftCartan.lean) | ba9e9ea0d6b848f398cf25c7bef93b482d9b18a7 | 3d84c459ae01211ab48c451d54561d3a45132c74f98dd3adf836717f7b3ab255 | 7 |
| [LeftSpinor](XuGap/LeftSpinor.lean) | ff54b27f36b2e7409278f1efd6aebcbf888170ab | bbfd85719fb00106b498672bded9dd6a7ed41b200f8980e5bddf2681d5ed2b71 | 4 |
| [MeanTensor](XuGap/MeanTensor.lean) | 61a5a047202a06a82daf6b8a140c7fd0b7ba73f3 | 01cb72e0b51a5034c2450160c51307db63db85ba169ec3dac230807d65bfad15 | 5 |
| [PhysicalPointAxes](XuGap/PhysicalPointAxes.lean) | e281b28e8f6f30e202060325f5d2a641fee95c66 | 710f2bd53fdd70de4a06d3d92ca92c80f53c1694395c2bf670e90c9838e2531c | 4 |
| [PointAxisLift](XuGap/PointAxisLift.lean) | e8f504c3073d54f8fa38e33a2f4a97d611c68d43 | 053334e57affe6a092b2162076098fbd5e535600ad0d4e13e00638e39a14806f | 5 |
| [PointOrbitWeights](XuGap/PointOrbitWeights.lean) | 220fd5182427831343d23c6c9d03be43010faa1d | b949a93943646cf2880ce2051624113d51dd78e224053af3e3557677a9283467 | 5 |
| [PolarizedCollision](XuGap/PolarizedCollision.lean) | bd2a3456d4d2b3aaf7d38d71e03a719c9dd771be | 07e0cad268d54c377725ffd6e7659037ecbd58b90f5bbc441e627a9fe5e9ef46 | 5 |
| [PrimitiveMiddle](XuGap/PrimitiveMiddle.lean) | c0658b9f35d0c764f995b52433eb04481084d1e0 | a59fd10fa22797d34be05ae8a63452edd1a316cc424993dc1662fef919032c89 | 4 |
| [RealExponentialOrbit](XuGap/RealExponentialOrbit.lean) | 7f1c8d3cbf9f91d5750d95e0ef4a4916dc3f643b | 837fe74f8ee72bb6bebc77e3f7d454776f6a1be42741fea3fbec0030752c9044 | 2 |
| [SpinCentral](XuGap/SpinCentral.lean) | 3c82ef6596392a8de75d5e83952abe1d795ff2b4 | 44406e4f00540d695d5643c4bef616ffab9cbb5f219c9b12b50016d109a20dbc | 8 |
| [TensorCollisionRay](XuGap/TensorCollisionRay.lean) | 5024b6242ddc6a74139563ca9ddcbad9e8902cd3 | f81e640e060d7c54f5680c953c20c80736c3f51d4224626ad29fb9be46553fad | 1 |

Signed by OpenAI Codex GPT-6 /root/heat_audit, 28 December 2026, 03:32:17 UTC.
