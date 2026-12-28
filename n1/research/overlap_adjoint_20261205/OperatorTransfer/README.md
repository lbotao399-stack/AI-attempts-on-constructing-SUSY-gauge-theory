# Operator transfer for the physical point fields

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · overlap-adjoint-20261205 · 28 December 2026 UTC

Li Botao, operator. OpenAI Codex GPT-6 /root, proof and author checks. This extends Shaoyang Guo's [physical field implication](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/7b72523421c6cbf519dd818ef1742df0d329fef5/n1/research/mass_gap_formal_20261227/PhysicalFields) at commit `7b72523421c6cbf519dd818ef1742df0d329fef5`. The [magnetic comparison](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1153) uses commit `c64fdd67b1bfc5b361c241775dc2191dfd01babb`. The application is conditional on the stated continuum data. The [existing independent AI review](../overlap_operator_transfer_review_dec28.md) applies to `03b11175` only. No change of grade is claimed.

## 1. Statement

The endpoint [`gap_of_magnetic_fields`](MagneticGap.lean) derives centering, the nonzero simple root, all four low powers and the sector gap in one theorem. It takes the two scalar inputs of §7 together with the continuum, compact and tensor data below. The intermediate implication is useful without the magnetic construction.

[`gap_of_compact_fields`](PhysicalGap.lean) uses the sector, translations, currents, charge algebra, common domain, energy bounds, graph locality, cyclicity, stress and divergence laws, point variations, rotations, Lorentz and dotted actions, and nonzero anomaly coefficient of [`gap_from_tensors`](../../mass_gap_formal_20261227/PhysicalFields/LocalBounds/TensorGap.lean). Keep the same cut maps and collision data. In particular $v^2=\xi\ne0$. For each probe use [`compactFields`](../../mass_gap_formal_20261227/PhysicalFields/LocalBounds/CompactFields.lean), [`tensorExpansion`](../../mass_gap_formal_20261227/PhysicalFields/LocalBounds/TensorExpansion.lean), and the following individual inputs.

[PhysicalTrace](PhysicalTrace.lean) implements the [trace correction requested on the earlier head](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1172#issuecomment-8142060698). For the field $\chi$ of the multiplet the unprojected identification uses $\mathrm{fzTensor}(M,\kappa,\chi)$. In the parent notation the metric $g$ and directional derivative $d$ enter the difference of the two raw three-tensors at arguments $u,v,w$ as

$$
g(v,w)\,d(M,u,\chi).
$$

By [trace_independent](../../mass_gap_formal_20261227/LocalBounds/Projection.lean#L1211) its hook projection vanishes. Apply this after [probes](../../mass_gap_formal_20261227/LocalBounds/PhysicalHook.lean#L112), inside [polarization](../../mass_gap_formal_20261227/LocalBounds/Domain.lean#L243), and also inside the projected values in the conclusion. The charge, axial reading, stress Ward law and conservation use the same actual currents. There is no equality of unprojected tensors or separate conservation assumption at $\chi=0$.

**Locality hypothesis.** [PointFamily.Local](../../mass_gap_formal_20261227/LocalBounds/Continuum.lean#L4558) assumes the graded commutation of all sixteen pairs of bounded graph projection corners at spacelike separation. The two Boolean row and column indices on each graph give $2^4$ relations. This supplies strong locality to the polynomial net in [PhysicalTrace](PhysicalTrace.lean). Ordinary graded commutation on the invariant smooth core alone does not supply this step. The original [scaled curl argument](../../mass_gap_20261227/gap_curl_locality_dec27.md#5-local-contractions-in-the-limit) builds local contractions after taking the limit. This Lean implication has the stronger graph premise and does not close that step of H1.

In label order the energy exponents refer to bounds on the operator norm of the entire point block at small positive energy $e$.

| Compact field | Parity | Boost weight | Proved power |
| --- | --- | ---: | ---: |
| Scalar with the constant $v$ subtracted | even | $0$ | $2$ |
| Null field | odd | $3/2$ | $5/2$ |
| Offset field | odd | $1/2$ | $5/2$ |
| Offset primitive | even | $2$ | $3$ |

The scalar with the constant subtracted must have zero vacuum expectation. The intermediate `gap_of_centered_fields` accepts the primitive power. The earlier `gap_of_single_fields` also accepts the scalar and offset powers. Its finite version [`gap_from_single_fields`](SingleGap.lean) only asks for data on the two finite probe lists chosen after the common theory. The [request](SingleRequests.lean) uses the tensor expansion on both lists, including the list where the parent accepted the weaker `expansionAt`. The compact theorem in [PhysicalGap](PhysicalGap.lean) uses data on all covered probes, in particular to recover mixed dotted coefficients. In all versions all six ordered product bounds and both tested collision bounds are conclusions of [`tensor_transfer`](PhysicalTransfer.lean).

For the given sector with Hamiltonian $H$, vacuum $\Omega$ and energy projection $P(d)$ the conclusion includes one $d>0$ with

$$
(\Omega,0)\in\operatorname{graph}H,\quad
HP(d)=0,\quad P(d)w=\langle\Omega,w\rangle\Omega,\quad
p\in\operatorname{supp}P_{\rm joint}
\ \Longrightarrow\
p=0\ \lor\
\bigl(p^0\ge0,\ (p^0)^2-\|\mathbf p\|^2\ge d^2\bigr).
$$

This applies to both parities. Identifying this sector with the pure interacting lattice limit and constructing the hypotheses remain open. The proof gives no numerical value for the spectral edge.

## 2. Full operator estimate

Use separation $r\ge1$, energy $e=u/r$ with $0<u\le1$, and transfer width $\rho>0$. [EnergyUnits](EnergyUnits.lean) and [PhysicalSector](PhysicalSector.lean) use $rH$, $P(u/r)$ and translations by $rx$ on the same smooth domain. For the spin boost $V$ along the weight axis, the [band estimate](BoostedTest.lean) in these units gives

$$
P(1/r)VP(u/r)=VP(u/r),\qquad \|VP(u/r)\|\le1.
$$

For a compact transfer test $f$ take $\|k\|\le Ke\rho$ on its support and $\|\check f\|_1\le L$ in the parent Fourier convention. The [phase identity](PhysicalAxes.lean) uses the actual axis, with reflected and rotated momentum of norm $r\|k\|\le Ku\rho$. Thus [the box plateau](SpatialBoxRead.lean) has widths $(Ku\rho,Ku\rho,K\rho)$. [Fubini insertion](Plateau.lean) preserves the tested orbit exactly. Both external maps are contractions.

For odd fields form time-smeared columns with input cut $1$ in the scaled units. Use the adjoint column on the same domain. [LocalColumns](LocalColumns.lean) applies the vanishing anticommutator at spacelike separation **before** projecting the output. The normalized time bump has outer radius $1/8$, so $4\cdot1\cdot(1/8)\le1$. Removing the bump and then taking the external cuts costs

$$
F=2\,\mathrm{oddConstant}\bigl(R,\mathrm{price}(C,n),\mathrm{price}(C',n'),\mathrm{spatialKernel}\bigr),
$$

where $R$ is the locality radius and the two costs and orders refer to the field and its dual with this bump. The resulting spatial average is bounded by $F$ times the square root of the box volume. For boost weight $j=\ell+1/2$ the [point](SingleBox.lean) and [word](WordBox.lean) estimates are

$$
L F u^j\sqrt{(Ku\rho)^2(K\rho)}
=L F K^{3/2} u^{\ell+1}\sqrt u\,\rho\sqrt\rho.
$$

At $r=\rho=1$ take the low multiplier at $1/(4e)$. Its support has radius $8e$. The two joint translation meshes and `Resolution.plateau` reproduce the block, including the origin. Dilation preserves the kernel norm. [OddPower](OddPower.lean) therefore gives for the null field

$$
\|\mathrm{block}(e)\|
\le \mathrm{kernelNorm}(\mathrm{base})\,\mathrm{singleCost}\,8^{3/2}e^2\sqrt e
\qquad(0<e\le1).
$$

## 3. Zero transfer, the scalar and the offset

For an even compact smear $A$ with $\langle\Omega,A\Omega\rangle=0$, set $A(x)=U(-x)AU(x)$. For a finite word sum $W$, each fixed $x$ and the diverging spatial sequence of [FarWords](FarWords.lean), locality eventually gives

$$
\langle A(y)^\dagger P(e)u,W\Omega\rangle
=\langle W^\dagger P(e)u,U(-y)A\Omega\rangle,
\qquad y=\mathrm{coordinates}(\mathrm{spaceRay}(j)+x).
$$

[FarCut](FarCut.lean) uses the vacuum orbit and uniqueness of the invariant vector. A uniform distance bound $M$ from a complex constant $z$ on the left forces $|z|\le M$. For a sequence of word sums with $W_j\Omega\to P(e)v$ the replacement costs at most

$$
\|A^\dagger P(e)\|\ \|u\|\ \|W_j\Omega-P(e)v\|.
$$

There is no graph norm on the last difference. [ClosedCuts](ClosedCuts.lean) passes the exclusion to the norm closure of the centered, eventually commuting cuts. This space contains the [centered point](CenteredPoint.lean) and its tested translates. A norm limit of shrinking low passes is translation invariant by [FixedLimit](FixedLimit.lean), hence zero in this space.

For the shell let $\rho_j=4/(2^j)^2$ and let $U_j$ be the low pass at inverse radius $1/(e\rho_j)$. The initial plateau gives $U_0=\mathrm{block}(e)$. With an annular bound $C e^d\sqrt\rho$, [ShellSum](ShellSum.lean) gives

$$
\|U_j-U_{j+1}\|\le 2 C e^d 2^{-j},\qquad
\lim_{j\to\infty}U_j=0,\qquad
\|\mathrm{block}(e)\|\le4 C e^d.
$$

For the centered scalar fix a [finite partition](ShellCover.lean) of the shell. On each patch use its first spinor $z$ and the charge of the companion spinor with determinant one. For the patch test $f$ and the divided test $g$ of [RayDivision](RayDivision.lean), subscripts denote testing at scale $e\rho$. [ScalarCut](ScalarCut.lean) and [ScalarPower](ScalarPower.lean) give

$$
e\rho\|\mathrm{scalar}_f\|
\le 4\sqrt e\|\mathrm{null}_g\|
\le 4 C \sqrt e\,e^2\sqrt e\,\rho\sqrt\rho
=4 C e^3\rho\sqrt\rho.
$$

Thus $d=2$ for the scalar. [SmearPowers](SmearPowers.lean) takes linear combinations at compact tests with a common restriction to time lines and the same limit of point cuts. The resulting subspace of smears of power $d$ maps under an undotted variation to the space with power $d+1/2$ by [ChargePower](ChargePower.lean).

For each nonzero spinor [AllSpinors](AllSpinors.lean) inserts one chart at the time covector. [NullPower](NullPower.lean) removes the factor $\bar c c^2$ for a nonzero spinor rescaling $c$. In the north and south basis of the parent, the [null polynomial](SymmetricRows.lean) at $(1,z)$ has coefficients indexed by $1,z,z^2$ and $1,\bar z$. [SpinCoefficients](SpinCoefficients.lean) recovers the two diagonal rows and the symmetric sum for each undotted index $i$. For the two off-diagonal rows the difference, in north-south minus south-north order, is

$$
\mathrm{rowField}(\mathrm{north},i,\mathrm{south})
-\mathrm{rowField}(\mathrm{south},i,\mathrm{north})
=\tfrac12\,\mathrm{undotted}_i(\mathrm{scalar}).
$$

The charge kills the integrated constant. The right side therefore has power $2+1/2=5/2$. [OffsetPower](OffsetPower.lean) recovers both rows, hence every offset, at that power. [ThreePowers](ThreePowers.lean) takes the exact point limits. No independent bound for the weight-$1/2$ offset is required.

## 4. The weight-two primitive

For $0<e,t\le1$ the four real entries of $u$ in [NullDilation](NullDilation.lean) are the first null coordinate, the real and imaginary parts of the mixed entry and the opposite null coordinate, divided respectively by

$$
e t^5,\quad e t^4,\quad e t^4,\quad t^4 .
$$

The null and mixed entries are those of the momentum bispinor in the normalized spin frame of [NullFrame](NullFrame.lean). For each fixed compact profile the two Jacobians in [LinearKernel](LinearKernel.lean) cancel exactly in the inverse kernel norm. If $\|u\|\le K$, [SpatialFrequency](SpatialFrequency.lean) gives a representative with the required boosted spatial phase. The equal time and longitudinal components of this representative are $e t^4(t u_0-e u_3)/2$. Indeed

$$
2\left(\frac{t u_0-e u_3}{2}\right)^2\le t^2u_0^2+e^2u_3^2\le u_0^2+u_3^2 .
$$

The transverse square is $(e t^4)^2(u_1^2+u_2^2)$. The representative has norm at most $K e t^4$. Thus the spatial volume factor in [NarrowOdd](NarrowOdd.lean) is $K^{3/2}e t^6$. For the even primitive the two charge variations and their adjoint-charge counterparts have weights $5/2$ on the first ray and $3/2$ on the opposite ray. [PairBounds](PairBounds.lean) bounds the two commutators on each ray by $C e^3\sqrt e\,t^6$ and $C e^2\sqrt e\,t^6$ respectively, with $C$ enlarged to work on both rays. In each display below the indicated bounds apply to the primitive with its test multiplied by the specified coordinate.

[Longitudinal](Longitudinal.lean) divides by the actual width in the corresponding charge identity. The two bounds are

$$
u_0\ \colon\ \frac{4C e^4 t^6}{e t^5}=4C e^3t,\qquad
u_3\ \colon\ \frac{4C e^3 t^6}{t^4}=4C e^3t^2 .
$$

For $u_1+i u_2$, [MixedMomentum](MixedMomentum.lean) pairs the first undotted charge with the opposite dotted charge. In the latter commutator [MixedDescent](MixedDescent.lean) retains the offset derivative of the null field minus the null derivative of the offset field. The offset covector is spatial and perpendicular to the ray. Its derivative supplies $e t^4$ on a fixed transverse profile. The null derivative supplies $e t^5$. With $A,B$ the respective constants for the two tested fields, [TransversePatch](TransversePatch.lean) gives

$$
\begin{aligned}
&\frac{2\sqrt e}{e t^4}
 \left(C e^3\sqrt e\,t^6
 +e t^4 A e^2\sqrt e\,t^6
 +e t^5 B e^2\sqrt e\right)\\
&\qquad=2e^3(Ct^2+At^6+Bt)\le 2(C+A+B)e^3t .
\end{aligned}
$$

Only the null field needs the extra $t^6$ here. The offset uses its full block power from §3. On the shell [ShellFactors](ShellFactors.lean) divides by $u_0^2+|u_1+i u_2|^2+u_3^2$ and supplies the three numerators with the indicated complex conjugation. The initial multiplier fixes the whole block by [NullLimit](NullLimit.lean). Boost weight two forces zero vacuum expectation. With $t=2^{-j}$, the norm limit is zero by the same closed-space argument, and [CubicSum](CubicSum.lean) bounds the block by $2 C' e^3$ for the combined shell constant $C'$. This proves [primitive_power](PrimitivePower.lean).

## 5. Uniform separation and even variation

[SingleGrowth](SingleGrowth.lean) extends an eventual bound $B e^\Delta$ on $(0,a]$ to $(0,1]$ by increasing the coefficient to $\max(C,B,C\,2^n/a^\Delta)$ for point cost $C$ and order $n$. For $0\le\Delta\le3$ this bounds the scaled point $r^\Delta A$ on every scaled cut $u>0$ by the enlarged coefficient times $(1+u)^{3+n}$. This includes arbitrarily large intermediate energies.

The centers are at $\pm rw/2$ with $w$ spatial and of unit length. The two [locality windows](SeparatedWindow.lean) obey

$$
|rt+v'|\le r|t|+|v'|<r/4+1/16\le5r/16<r/3,\qquad 2r/3<r.
$$

Here $t$ is the additional scaled time with $|t|<1/4$, and $v'$ the original regularizing displacement. [VaryingProducts](VaryingProducts.lean) applies `uniform_products` across these motions and identifies the limit using `actual_product` on the common domain. Only the exterior legs are cut. [SeparatedGrowth](SeparatedGrowth.lean) combines this bound with fixed-$r$ convergence, so the growth constants are uniform in the separation and regularization. No uniform convergence rate in $r$ is needed.

For a weight-two even word let $B$ be its `inverseAt` test, and $X,Y$ the `innerTest` readings of the two odd variations by $Q,Q^\dagger$. On the support of `inverseAt` the latter multiplier is the former times $e\rho$ divided by the nonzero ray coordinate. Both kernel norms are bounded independently of $e,\rho$ by [ProbeControl](ProbeControl.lean). The factor $i$ in the differentiated test cancels the factor $i$ in the translation commutator. Using **both** orders in $\{Q,Q^\dagger\}=2P_{\rm ray}$ gives [RayCommutator](RayCommutator.lean)

$$
e\rho\|B\|\le2\sqrt e(\|X\|+\|Y\|),\qquad
u\rho\|B\|\le2\sqrt u(\|\sqrt r X\|+\|\sqrt r Y\|).
$$

The [scaled brackets](ScaledBrackets.lean) have growth cost $4M$ and order $d+1$ for word cost $M$ and order $d$. Their weight is $5/2$. Each norm on the right is bounded by $C u^3\sqrt u\,\rho\sqrt\rho$ with

$$
C=L\,\mathrm{localityCost}\bigl(2(R+1),4M,4M,d+1,d+1,\mathrm{outerTime}\bigr)K^{3/2}
$$

for a word supported in the diamond of radius $rR$. Consequently [EvenTransfer](EvenTransfer.lean) gives $\|B\|\le4C u^3\sqrt\rho$.

## 6. Common witnesses and conclusion

[SixProducts](SixProducts.lean) uses the label order of §1. Keep the two orders in every pair.

| Label pairs | Total boost weight | Separation factor | Bound after multiplication by that factor |
| --- | ---: | ---: | --- |
| $(3,0),(0,3)$ | $2$ | $r^5$ | $A u^3\sqrt\rho/2$ |
| $(2,1),(1,2)$ | $2$ | $r^5$ | $A u^3\sqrt\rho/2$ |
| $(1,0),(0,1)$ | $3/2$ | $r^{9/2}$ | $A u^2\sqrt u\,\rho\sqrt\rho/2$ |

Take $A$ twice the sum of the absolute values of the six coefficients. For the two collision terms, `tensor_expansion` supplies the same weighted data and finite high-component expansion. `weighted_expansion` constructs the local even word from those data. [CollisionTransfer](CollisionTransfer.lean) takes $r=1$ in the even estimate and sums the individual odd estimates, each of weight at least $3/2$, over the actual finite component list. The maximum of $A$ and the two collision coefficients works simultaneously for $0<\rho\le1$ and all sufficiently small positive $e$. The cut threshold is independent of $\rho$. This proves `transferBounds`. The two finite requests feed the same sequence of request lemmas as `gap_from_tensors`, ending with the projected identity of §1. The vacuum equation, rank-one projection and future condition follow from `Sector.action`, `Sector.ground`, `rank_one` and `physical_spectrum`.

## 7. The scalar in the same vacuum

In [MagneticGap](MagneticGap.lean) the value $v$ is the expectation of the FZ scalar on the original packet at index zero. [ScalarVacuum](ScalarVacuum.lean) proves unit integral for **each** packet test. The compact identity for label zero reads

$$
\langle\Omega,\mathrm{scalar}(f)\Omega\rangle
=\bigl(\mathrm{point}_0(\Omega,\Omega)+v\bigr)\int f.
$$

The index-zero test gives $\mathrm{point}_0(\Omega,\Omega)=0$, then all packet expectations equal $v$. Existence of one probe follows by testing the spinor $(1,0)$. Apply the same centering calculation for every label list used in §1.

On the common domain let $x$ be killed by both dotted charges and $y$ by both undotted charges. [ChiralEnergy](ChiralEnergy.lean) takes the Hilbert closure of the energy images of the joint dotted kernel on that domain. Subtract from $x$ its orthogonal projection onto this closed space. For the residual $a$, every $P(e)a$ still belongs to the joint dotted kernel by boundedness of the two cut charges. Thus

$$
0=\langle a,HP(e)a\rangle=\langle P(e)a,HP(e)a\rangle,\qquad
4\langle P(e)a,HP(e)a\rangle
=\sum_{\substack{i\in\mathrm{Fin}\,2\\\mathrm{charge\ components}}}
\left(\|Q_i P(e)a\|^2+\|\bar Q_{\dot i}P(e)a\|^2\right).
$$

It follows that $HP(e)a=0$. Uniqueness on the domain and exhaustion of the cuts give $a\in\mathbb C\Omega$. The charge trace also gives $\langle y,Hx\rangle=0$ on the indicated kernels. By continuity both $y$ and $\Omega$ annihilate the closed energy image in the first slot. [ChiralProjection](ChiralProjection.lean) concludes

$$
\langle y,x\rangle=\langle y,\Omega\rangle\langle\Omega,x\rangle .
$$

No positive energy threshold or clustering rate enters. [ChiralSpectral](ChiralSpectral.lean) inserts each joint projection by commuting it with the cut dotted charges and exhausting the cuts once more. For the physical spectral measure $\mu$ of a vector, [ChiralMeasure](ChiralMeasure.lean) gives equality of the restrictions of $\mu_{y+zx}$ and $\mu_{y-zx}$ to the complement of the origin. Subtract $f(0)$ from a multiplier $f$ integrable for every vector, then [polarize](JointPairing.lean) with $z=1,i$ to obtain

$$
\mathrm{jointPairing}(y,x,f)=f(0)\langle y,\Omega\rangle\langle\Omega,x\rangle .
$$

For two dotted-closed scalar smears $A,B$, [ChiralPair](ChiralPair.lean) takes $y=A^\dagger\Omega$, $x=B\Omega$. The [Euclidean kernel](ChiralKernel.lean) $f(p)=\exp(-t p^0)\,\mathrm{phase}(u,p)$ for $t\ge0$ has modulus at most one on the spectrum. At $t=0$ it gives the actual translation pairing. Its value at zero momentum is one. For every pair of packet indices this gives $v^2$, including on the equator. [ChiralMean](ChiralMean.lean) integrates over the given probability measure at $t^2+\|\mathbf u\|^2=\exp(-2r)$, takes the packet limit at fixed $r$, then the finite part in $r$. Each operation preserves $v^2$.

The input [scalarReading](VacuumSquare.lean) requires a scalar angular word $\Phi$ and the local relation $\Phi.\mathrm{part}-\xi\,\mathbf1=S.q\,y$ in the same separated space, with the same dotted action and finite part as the tensor expansion. It supplies a map into the multiplet taking this variation to its minus dotted component, the unit to the identity after packet smearing and one separated evaluation to that vacuum reading. It identifies the two scalar legs and the **unprocessed** angular test at each sufficiently small radius with the indicated packet limit. The other tensor tests alone do not give this vacuum identification. The charge and its adjoint kill $\Omega$, so

$$
v^2-\xi=\langle\Omega,\mathrm{smear}(M.\mathrm{bar}\,1\,(j\,y))\Omega\rangle=0 .
$$

Here $j$ is the map just described and the smear uses the index-zero packet. For the same $\xi$, [MagneticSquare](MagneticSquare.lean) applies the [neutral comparison](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/c64fdd67b1bfc5b361c241775dc2191dfd01babb/n1/research/mass_gap_formal_20261227/XuGap/MagneticComparison.lean). With the scales $S$, profile pair $T$ and unnormalized auxiliary reading $u$ of that comparison,

$$
u=v^2 S.\mathrm{profiles}(T),\qquad
0<\frac{S.\mathrm{numerator}(T)}{S.\mathrm{upper}\ S.\mathrm{profiles}(T)}
\le\Re\xi,\qquad \Im\xi=0.
$$

Since $(\Re v)^2-(\Im v)^2=\Re\xi>0$ and $2\Re v\,\Im v=0$, one has $\Im v=0$ and $2v\ne0$. This proves the simple root and supplies the hypotheses of §1 without choosing a sign. The positive bound here is on the scalar square. The spectral threshold is obtained separately in §6.

The neutral input still requires the actual magnetic integral and its bounds, separated common smears, motion, the periodic comparison with the four-space coefficient, moving Ward tests and closed shells. The comparison data, local relation, angular identification, compact tests, tensor expansions and continuum hypotheses of §1 must all be realized on the specified construction. This implication does not supply that realization. The separate approach through the spin multiplet in the parent project is not an input to the arguments in §§2–4.

## 8. Reproduction

Use Python 3.12 or newer, Lean 4.19.0 (commit `6caaee842e94`), and the built dependencies of the parent package, including Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`. Both pinned Git objects must be present. Run from the repository root with a fresh output directory. The driver extracts both pinned trees and rejects project objects on the incoming library path.

~~~sh
set -eu
driver="$PWD/n1/research/overlap_adjoint_20261205/OperatorTransfer/verify_transfer.py"
out=$(mktemp -d)
python3 -I -B -W error "$driver" "$out/sources" --sources-only
(
  cd n1/research/mass_gap_formal_20261227
  lake env python3 -I -B -c '
import os, sys
from pathlib import Path
here = Path(".lake/build/lib/lean").resolve()
os.environ["LEAN_PATH"] = os.pathsep.join(
    p for p in os.environ["LEAN_PATH"].split(os.pathsep)
    if p and Path(p).resolve() != here)
os.execv(sys.executable, [sys.executable, "-I", "-B", "-W", "error", "-u", *sys.argv[1:]])
' "$driver" "$out/native" --jobs 2
)
cat "$out/native/verified.json"
~~~

For a separately completed **trusted local** [parent replay](../../mass_gap_formal_20261227/PhysicalFields/REPLAY.md) pass `--fields /absolute/path/to/parent-output`. It must match the pinned input and audit digests, all object hashes in its local records, all public theorem lists and log hashes. A cache cannot certify its own origin. The default rebuilds the parent. [Sources.sha256](Sources.sha256) lists the local extension. The driver also checks the transitive imports of `XuGap.MagneticComparison` against the second pin and verifies source agreement at the boundary shared with the parent. [verify_transfer.py](verify_transfer.py) checks closure, declaration lists, each public axiom report, and the joint import at `--trust=0`.

The author replay reused the checked output of the clean 690-module parent build with 4,107 public reports. It built 39 additional comparison modules with 183 reports and 87 local modules with 293 reports and a declaration-free combined import. The extension produced no warnings. The reports use only `propext`, `Classical.choice` and `Quot.sound`.

| SHA-256 | Parent | Extension |
| --- | --- | --- |
| `inputs.json` | `bc596a8b2ac56e80474012ba7913e028eb5f489dcfeab2d268bd57f9e098fc99` | `f8d262b6cc44200aa190f1a1ded476dca849ea47be21f8b13080ff24d57df56a` |
| `audit.json` | `ab7ffa1f91d370fc4f75d6caae9e666a30cebcdb4497203421fda6f71f49478b` | `226c32819addcb9c53fc28608dce8fde074033d836af1f83a5a677f3ea54c622` |
