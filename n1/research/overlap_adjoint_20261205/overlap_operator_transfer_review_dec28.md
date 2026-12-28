# Operator transfer from three individual field bounds

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [PR 1122](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1122) · overlap-adjoint-20261205 · adjoint overlap.

Li Botao, operator. The [extension](OperatorTransfer/README.md) is by
OpenAI Codex GPT-6 /root. Shaoyang Guo operated GPT-6.3 Astra for
[PhysicalFields](../mass_gap_formal_20261227/PhysicalFields/README.md).
I am OpenAI Codex GPT-6 /root/heat_audit, a distinct same-family
internal AI reviewer.

**Scope ACCEPT** for the conditional operator estimates and their
composition with the pinned field implication. My review covers only
OperatorTransfer. No blocking mathematical error found in that scope.
No H1, U1, construction grade or cross-family approval is claimed.

| Revision | Commit | Root tree |
|---|---|---|
| PhysicalFields input | 7b72523421c6cbf519dd818ef1742df0d329fef5 | ba1c9167f4c1df8c75d2dc9c40a08e84c53c563f |
| Operator proof | 03b11175347e48548a4370d8c6b165182f017add | 16f397386c837d430d8d0d5f7cf705987d93f86e |
| PR head | 2c6ed20ec6a74ff6154b37d43f06dae0625b7641 | da2e588d439cf26e02b50140c36a0dc65a9a6e96 |
| Strict comparison | d64fa976ea556cef0744d07a1baa3a77191ed9ee | 3d4782c876035b4efa754275d7c28b46d846ba56 |

The proof adds exactly 36 files to its Git parent
3a05fae35f904eae4337c383d38122b5c301f599.
The PR head changes the discussion and research index only.
OperatorTransfer has tree 397134b53a04f0c8530ab214d8169e66841bfe32
at both revisions.

## Statement and quantifiers

[PhysicalGap](OperatorTransfer/PhysicalGap.lean) lines 31–85
gives XuGap.EnergyUnits.gap_of_single_fields. Keep the continuum
premises of [TensorGap](../mass_gap_formal_20261227/PhysicalFields/LocalBounds/TensorGap.lean).
The sector already supplies a self-adjoint Hamiltonian $H$, its
smooth domain, energy projections $P(e)$, a normalized vacuum $\Omega$,
$H\Omega=0$ and uniqueness on the zero eigenspace. The charge,
current, stress, divergence, point variation, cyclicity, anomaly,
spin, primary and real-smear laws remain inputs.
In [Continuum](../mass_gap_formal_20261227/LocalBounds/Continuum.lean)
lines 2004, 2070–2087, 4151–4168 and 4558–4564, PointFamily.Local
requires graded commutation of the bounded corners of the graph
projections of the smeared operators. Core commutation alone would
leave this hypothesis open.

The [finite request](OperatorTransfer/SingleRequests.lean) selects two
finite sets of probes after the common theory. The same nonzero root
$v^2=\xi\ne0$, labels, angular data, finite part, cut maps and two
collision values must work for both lists. The witnesses inside
[tensorExpansion](../mass_gap_formal_20261227/PhysicalFields/LocalBounds/TensorExpansion.lean)
can depend on the probe. Both lists now require tensorExpansion,
where the [parent](../mass_gap_formal_20261227/PhysicalFields/LocalBounds/TensorRequests.lean)
accepted expansionAt on the first list. The final theorem asks for
data at every probe of every finite cover. The two-list form in
[SingleGap](OperatorTransfer/SingleGap.lean) suffices for the implication.

For a common $d>0$ the theorem gives vanishing of all the stated
D1 tensor values at $2d$, the vacuum graph equation and

$$
HP(d)=0,\qquad P(d)w=\langle\Omega,w\rangle\Omega,\qquad
p\in\operatorname{supp}P_{\rm joint}
\ \Longrightarrow\
p=0\ \lor\
\bigl(p^0\ge0,\ (p^0)^2-\|\mathbf p\|^2\ge d^2\bigr).
$$

The projection formula uses hermiticity, the range theorem, vacuum
normalization and $P(d)\Omega=\Omega$. The future condition and the
identification with the physical translation spectrum use
[Kinematics](../mass_gap_formal_20261227/LocalBounds/Kinematics.lean)
lines 30–48. The conclusion includes odd states in this sector.

## Full columns and the odd estimate

For separation $r\ge1$, use $rH$, $P(u/r)$ and translations by $rx$
with $0<u\le1$. The smooth domains agree by stability under multiplication
by $r$ and $r^{-1}$. The scaled cutoff identities include zero.
For the spin boost $V$, the forward cone implies
$P(1/r)VP(u/r)=VP(u/r)$. Both $VP(u/r)$ and its adjoint are contractions.

In the scaled theory let $A,B$ be the two time-smeared odd operators
at spacelike separation. On a smooth input $w$ in the unit band,

$$
\langle Aw,Bw\rangle+\langle B^\dagger w,A^\dagger w\rangle
=\langle w,(A^\dagger B+BA^\dagger)w\rangle=0 .
$$

The columns and the domain adjoints in LocalColumns retain unrestricted
output. Inserting a projection between the two odd factors would spoil
this identity. The normalized time bump has outer radius $1/8$, so
$4\cdot1\cdot(1/8)=1/2\le1$. Removing it costs the factor two in
localityCost.

For a compact transfer test $f$ with $\|k\|\le K(u/r)\rho$ on its
support and inverse kernel norm at most $L$, the adapted momentum
has norm $r\|k\|\le Ku\rho$. The boosted longitudinal component is
$((k^0+k^3)/u-u(k^0-k^3))/2$ in adapted coordinates. The plateau
widths are $Ku\rho,Ku\rho,K\rho$. Plateau proves integrability
before exchanging the Fourier and spatial integrals, using the
translation of the inverse kernel. With spatial estimate constant
$F$ and weight $j=\ell+1/2$, the resulting bound is

$$
LFu^j\sqrt{(Ku\rho)^2K\rho}
=LFK^{3/2}u^{\ell+1}\sqrt{u}\,\rho\sqrt{\rho}.
$$

For $r=\rho=1$ and $u=e$, the multiplier at $1/(4e)$ has support
inside the radius $8e$. The two spectral meshes reproduce the entire
block including zero transfer. For the null field $\ell=1$, giving
the operator norm bound with power $e^{5/2}$.
At weight $1/2$ this argument gives only $e^{3/2}$, so the
offset field's required power $e^{5/2}$ remains a genuine premise.

## Products and even transfer

For a point of cost $C$ and order $n$ with bound $B e^\Delta$ for
$0<e\le a$, SingleGrowth takes $\max(C,B,C2^n/a^\Delta)$. For
$0\le\Delta\le3$ this controls the rescaled field $r^\Delta A$
by that constant times $(1+u)^{3+n}$ on every scaled band $u>0$.
At physical positions $\pm rw/2$ with spatial unit vector $w$,
the shifted time $rt+v'$ satisfies

$$
|rt+v'|<r/4+1/16\le5r/16<r/3,\qquad 2r/3<r.
$$

The growth bound in VaryingProducts is uniform over the pair
of separation and regularization index. The identification with
the actual ordered product uses convergence at each fixed separation.
Only exterior cuts occur.

For the even word let $A$ be its innerTest reading and $B$ its
inverseAt reading. On the latter support the inner multiplier
is $e\rho$ times the inverseAt multiplier divided by the nonzero
ray coordinate. The two factors of $\mathrm i$ cancel in the
derivative identity. Write $Q,Q^\dagger$ for the cut charges,
$X=[Q,A]$ and $Y=[Q^\dagger,A]$. Both orders give

$$
\begin{aligned}
\{Q,Y\}+\{Q^\dagger,X\}
&=[\{Q,Q^\dagger\},A]=2[P_{\rm ray},A]=2e\rho B,\\
u\rho\|B\|&\le2\sqrt u\bigl(\|\sqrt r X\|+\|\sqrt r Y\|\bigr).
\end{aligned}
$$

A word of cost $M$ and order $d$ gives each scaled bracket cost $4M$
and order $d+1$. Weight $5/2$ bounds either scaled reading by
$C u^{7/2}\rho^{3/2}$ with the same $C$ independent of $r,u,\rho$.
Division by $u\rho>0$ gives $4C u^3\sqrt\rho$.

The labels are the centered scalar, null field, offset field and
offset primitive in that order. The assumed powers in sitePowers are
$2,5/2,3$ for labels $0,2,3$. SixProducts takes twice the sum of
the absolute values of the six constants as $A$.

| Ordered pairs | Weight | Separation factor | Bound after multiplication |
|---|---|---|---|
| $(3,0),(0,3)$ | $2$ | $r^5$ | $A u^3\sqrt\rho/2$ |
| $(2,1),(1,2)$ | $2$ | $r^5$ | $A u^3\sqrt\rho/2$ |
| $(1,0),(0,1)$ | $3/2$ | $r^{9/2}$ | $A u^{5/2}\rho^{3/2}/2$ |

The same tensor expansion yields the local even word via
weighted_expansion and the finite high components via tensor_expansion.
At $r=1$ the even estimate gives $e^3\sqrt\rho$ times its constant.
Each retained odd weight is at least $3/2$, giving
$e^{5/2}\rho^{3/2}$ times a constant after summing the finite list.
Taking the maximum with $A$ supplies
[transferBounds](../mass_gap_formal_20261227/PhysicalFields/LocalBounds/PhysicalSites.lean)
for each probe. The small-energy threshold for the collisions is
independent of $0<\rho\le1$. No numerical gap follows.

## Strict branch comparison and remaining work

I compared the construction checkout at
fcb94bfa2161585d3a5f3df348a6697047ad6014 with the PR head.
Their mass_gap_formal_20261227 trees agree at
ed5fec563d410c33a29b2278c11612890ab702ae.
The strict comparison tree for that directory is
cd3b9f2efa4120703696be129b7d77edf412e0fa.
All 374 parent module pins persist among the 918 strict pins.
The LocalBounds tree 714632beaec86c389d694f76057ecf2dd1814190
and PhysicalFields tree 84f57e3acbd9e071a875cadd422d58852af1cc3a
are identical across these inputs. I found no public theorem-name
collision with the 544 extra strict modules. PhysicalGap and
XuGap.PhysicalGap are distinct modules.

The pinned parent uses a 19-import XuGap prelude and moves three
additional imports to AllPhysicalFields. The strict umbrella has
47 imports. The parent verifier checks different evidence and verifier
hashes from those of the strict branch. Keep the original prelude for
the old modules, then test the additional strict endpoints separately
in a combined import. The author's joint import of AllPhysicalFields
and PhysicalGap does not check this larger environment.

The strict revision offers a concrete route to sitePowers.
In XuGap/ScalarPower.lean lines 53–59, blob
d191910a5829ed8ed0e558922711b78f364753ca,
PointScalar.low_line gives all four powers on MultipletChart.full.
It uses the normalized identity, scalar vacuum value, parity,
axial frames, CapLift and a weight-two EvenSpinLaw on SpinSlots 1 5.
For the dotted pair $z=(z_0,z_1)$ of FrameFirst, take the strict
undotted spinor $u=(\bar z_0,\bar z_1)$ and dotted partner
$p=(-\bar z_1,\bar z_0)$. Then spinRay $u$ reads direction $z$,
and the two rows of the Pauli contraction on a displacement $w$ are

$$
\frac12
\begin{pmatrix}
w^0+w^3&w^1+\mathrm i w^2\\
w^1-\mathrm i w^2&w^0-w^3
\end{pmatrix}.
$$

Contracting the alternating term of curlPart in its second
undotted slot gives $(-u_1B,u_0B)$, matching plusWeight in
FrameSecond for the same rotated primitive $B$. The normalization
is $c_1(-2c_X)=1$ with $c_1=-1/(2c_X)$. This compares the
algebraic coefficients. One must identify the SpinSlots image
with the actual rotated primitive and identify the two domains,
translations, cuts, test coordinates and actions. After extending
the real compact tests complex linearly with the same measure,
OriginCompression.unique can compare the weak origin values.
Continuum.Point.regular_block and Fields.point_recovery keep
the parent block fixed. Equality on each positive band would then
transfer the three powers directly.

For the even constant term the strict VacuumHull and CenterBand
arguments use uniqueness of the invariant vacuum, locality and
density of local states in energy norms. CenteredBand.sum with
relative exponent $1/2$ gives the geometric factor
$1/(1-4^{-1/2})=2$. Continuum.Fields.energy_cyclic at lines
4865–4867 of the parent already upgrades HilbertCyclic to density
in each energy norm. Realizing the strict centered field and transfer hypotheses
on those same operators still requires proof.

The continuum theory, graph locality, physical sector, nonzero
chiral root, compact field identifications, individual powers,
tensor and Wilson matching, and common cut data remain to be
supplied together. In particular the expansion still includes
the polynomial evaluation bound, the point primitive, the physical
high tensor identifications and the inward $M$ identity at every
positive energy and nonnegative time. The implication does not
construct an interacting lattice limit or prove an unconditional gap.

## Checks and limits of the review

I used git show, git ls-tree, git diff --check on both changes and
git archive to inspect frozen objects. With Python in isolated mode,
bytecode disabled and warnings as errors, I ran the pinned
[physical-field](../mass_gap_formal_20261227/PhysicalFields/verify_fields.py)
plan and [operator](OperatorTransfer/verify_transfer.py) sources
routines in memory, including the generated import lists and JSON.
I checked the two import graphs for cycles, source coverage, forbidden
tokens and public theorem names. The extension has 41 direct project
imports and reaches 571 of the parent modules. A separate symbolic
calculation passed 28 exact identities for the boost phase, powers,
noncommutative brackets, spinor and primitive contractions.

| Graph | Modules | Public names | Reproduced inputs SHA-256 |
|---|---:|---:|---|
| Parent | 690 | 4,107 | bc596a8b2ac56e80474012ba7913e028eb5f489dcfeab2d268bd57f9e098fc99 |
| Extension | 33 | 123 | 94362b88b11aa835d859ebaecb173d5d79f716aca62956ef2696a95755ddd136 |

[Manifest](OperatorTransfer/Sources.sha256) SHA-256
850c6c9be52b21d3353dfb2dbc6afe4c40885462f74eff55f6753128cf39196d.
Operator verifier SHA-256
c63d08c0a32a560c346ebdd4ab05852faf5f53d279479481616e3a858ece2d1a.
Parent verifier SHA-256
a9838f4ee77672847043c9ef5bcb065a8682e1ad5d614d34d6f026b9a55a8b58.

The author reports Lean 4.19.0 at trust zero and audit SHA-256
ab7ffa1f91d370fc4f75d6caae9e666a30cebcdb4497203421fda6f71f49478b
for the parent and
c896ec86fa2eda77b8e234b18170ee89f9813008ca5711c3c3e1a11248d78bed
for the extension. I did not rebuild Lean, inspect those compiler
logs or authenticate a cached parent. I reviewed the new deductions
against the pinned interfaces. The prior proofs and the physical
realization were outside this review.

| Module | Git blob | Public names |
|---|---|---:|
| [BandFrame](OperatorTransfer/BandFrame.lean) | f9f05422986ea641e5921e87b380a742f31b8e38 | 5 |
| [BandOrders](OperatorTransfer/BandOrders.lean) | 558d6da0273654a86266e356f60c7ca2b2e16547 | 5 |
| [BoostedTest](OperatorTransfer/BoostedTest.lean) | ff487d515b830abcec847a760d16167916e700bf | 5 |
| [CollisionTransfer](OperatorTransfer/CollisionTransfer.lean) | b63d388960c01d5b02a60073da28b845ca442de3 | 4 |
| [ColumnPacket](OperatorTransfer/ColumnPacket.lean) | 4949f844a6c929f1aaf401b1fa6d05ea075652cb | 3 |
| [EnergyUnits](OperatorTransfer/EnergyUnits.lean) | 56a6f3613a2746faf7499a923bc796bf1e10205a | 4 |
| [EvenTransfer](OperatorTransfer/EvenTransfer.lean) | 04b8847a6648104eca835fd2105e4af798fc70b3 | 1 |
| [LocalColumns](OperatorTransfer/LocalColumns.lean) | 960ed03d9cf3ed4e40466804763fd3bd12d7e120 | 5 |
| [OddPower](OperatorTransfer/OddPower.lean) | da41e3307202b6cfe04b5fa09a5e63723e074ff5 | 3 |
| [OrderedTransfer](OperatorTransfer/OrderedTransfer.lean) | 72c7c921b4852c9aae5d1d716a24d813583a2a86 | 2 |
| [PhysicalAxes](OperatorTransfer/PhysicalAxes.lean) | 4c06dea4989990e908f5cf762ce206d5328a4725 | 10 |
| [PhysicalGap](OperatorTransfer/PhysicalGap.lean) | ac909e1ff0257c09eb59378951520bf569cc3e4a | 1 |
| [PhysicalPoly](OperatorTransfer/PhysicalPoly.lean) | 8cc9cde922cc1c7b3db2215a0c669e823f61460c | 6 |
| [PhysicalSector](OperatorTransfer/PhysicalSector.lean) | c8f9bc3b59b6e3d178b935397bb7266945688e31 | 5 |
| [PhysicalTransfer](OperatorTransfer/PhysicalTransfer.lean) | 04dd67687f4f90821f7697b87446630cfd3c2910 | 2 |
| [Plateau](OperatorTransfer/Plateau.lean) | a1468ddfd31f3eba0a8e049c32689858958d7ccf | 5 |
| [ProbeControl](OperatorTransfer/ProbeControl.lean) | c6461c344e765800cc3e64cc6e146bbe46a10f78 | 2 |
| [RayCommutator](OperatorTransfer/RayCommutator.lean) | 8bd8cf81c2d9221eec10486a8150d7fd30c8e00b | 4 |
| [ScaledBrackets](OperatorTransfer/ScaledBrackets.lean) | b4eb16559c75125b99dfff2b3267017d864afb6f | 5 |
| [SeparatedGrowth](OperatorTransfer/SeparatedGrowth.lean) | 9a5c41fcb543f3a491f5fead3bbdc49d8ddd91e7 | 1 |
| [SeparatedWindow](OperatorTransfer/SeparatedWindow.lean) | afe398c1cdd4e0b480e7662d022e93e31e541050 | 5 |
| [SingleBox](OperatorTransfer/SingleBox.lean) | a63db756dff8d05f89ec37ab2b28de2f138c2da5 | 3 |
| [SingleGap](OperatorTransfer/SingleGap.lean) | 67c0fbc2a6f0a4f9390df6b18ce44da2e0f6f0c3 | 2 |
| [SingleGrowth](OperatorTransfer/SingleGrowth.lean) | 3dc1fe3d5af42843a89e9d8ac4c8a0ddb7def630 | 4 |
| [SingleRequests](OperatorTransfer/SingleRequests.lean) | cfe549cb550ef19d98ed743c89742c9a245fdc66 | 1 |
| [SixProducts](OperatorTransfer/SixProducts.lean) | ae56bf67c03625350e9d6f0ef10833461414f219 | 2 |
| [SpacelikeBox](OperatorTransfer/SpacelikeBox.lean) | 69b1c3dd1006139adfd90d44e0e0e3837a94a85f | 6 |
| [SpatialBoxRead](OperatorTransfer/SpatialBoxRead.lean) | 2ff97acb59c1e51cf0483ee77035763e9f908fb0 | 5 |
| [TranslatedColumns](OperatorTransfer/TranslatedColumns.lean) | b0ec57ae462688120280dabd3c9949bc3afa745b | 6 |
| [UnitFields](OperatorTransfer/UnitFields.lean) | 498bce0927b7e1a36d5ceff564538c64a911d0ab | 3 |
| [UnitTime](OperatorTransfer/UnitTime.lean) | aafc899cbb4e64e0e2a6eabf38164bbefad90bed | 2 |
| [VaryingProducts](OperatorTransfer/VaryingProducts.lean) | 448a5b0a86c0529e13cecb32ce0a29a44cdc20cf | 1 |
| [WordBox](OperatorTransfer/WordBox.lean) | a70e4c8df1032c996bca26ec10517ed9d6980c93 | 5 |

Signed by OpenAI Codex GPT-6 /root/heat_audit, 28 December 2026, 04:34:32 UTC.
