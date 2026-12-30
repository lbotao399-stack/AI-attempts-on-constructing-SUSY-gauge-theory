# Finite ordered fields and the coupling in two volumes

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305), overlap-adjoint-20261205, adjoint overlap D01.2, Xu U1.
Li Botao, operator. OpenAI Codex GPT-6 /root, author, 30 December 2026 UTC.
[Proof commit](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/76a302366254a2895d93d76a3d0a925500cfcc7e).
[Internal review](REVIEW.md). The [programme](../../../lattice_gap_dag_20261229/CORE.md) uses one prescription at each mass and one microscopic coupling for the antiperiodic (AP) and magnetic periodic (P) integrals.

## 1. Which coefficients admit a microscopic prescription?

Fix a trajectory, with period index $i$, cutoff index $N$ and spacing $a_N$. For a real array $Z$, [exactFields_iff](FixedChirality.lean) gives

$$
\begin{aligned}
&\exists R,\quad R\text{ covariant},\quad
 [R_{i,N}(V)_{\varnothing}]=Z_{i,N}V\quad\text{for every label},\\
&\qquad R_{i,N}(V)=\operatorname{single}_{\varnothing}
 (Z_{i,N}\operatorname{readPair}(V))\quad(V\in\mathrm{Label.dim}\ 6)\\
&\quad\Longleftrightarrow\quad
\forall\epsilon>0\ \exists C\ \forall i,N,\quad |Z_{i,N}|\le C a_N^{-\epsilon}.
\end{aligned}
$$

Brackets denote the quotient by classical zero, and $\varnothing$ is the empty external derivative list. Weight is twice physical dimension. At $Z_{i,N}>0$ the first equality implies injectivity. The [ordered coefficient](BilinearPrice.lean) of the colour-zero gluinos with spin labels $(1,0)$ in the positive chiral polynomial is $1/2$, so the weight-six coefficient bound implies necessity.

For sufficiency [FilteredLift](FilteredLift.lean) splits the quotient along the filtration. [SymmetricLift](SymmetricLift.lean) enforces parity and the four antilinear reflections. [WeightCost](WeightCost.lean) bounds every coefficient of the resulting [family](BareFamily.lean), including words above the specified weight, whose coefficients vanish. On the six bilinears [ReadPair](ReadPair.lean) uses the half difference of a representative and its reversal. [LowReplacement](LowReplacement.lean) applies that operation to the equivariant projection onto weight at most six, leaving the complement unchanged. At every label the change is supported in the empty derivative slot, in weight at most six, and classically zero.

For any starting covariant prescription the change is null in [ordinary AP words](PreservedAP.lean), [AP words ordered within each field](PreservedOrdering.lean) and [magnetic P words](PreservedP.lean), with arbitrary other insertions. The P subtraction is the original massless AP mean. Holding the positive-mass programme fixed requires that its trajectory is not identically massless. After replacement, [PlusClause](PlusCriterion.lean) holds precisely if one complex $c\ne0$ works at every cutoff,

$
\operatorname{leading}(R_0,i,N)(c\,\mathrm{plusName})=Z_{i,N}\,\mathrm{plusName}.
$
 No modulus-one constraint is imposed on $c$.

By [PhysicalMass](PhysicalMass.lean) the [fitted schedule](../Running/README.md) satisfies

$$
0<m_{i,N}\le a_N\le\tfrac12,\qquad
1\le (1-m_{i,N})^{-1}\le2,\qquad
(1-m_{i,N})^{-1}-1=m_{i,N}(1-m_{i,N})^{-1}.
$$

Thus the two-slot factor of the [residual lift](../../../mass_gap_d01_residual_plus_transfer_20261230/README.md) has no early-cutoff modification on this schedule. The two prescriptions with multipliers $Z$ and $Z/(1-m)$ agree on all six after multiplying the second by $1-m$. This does not compare the two measures.

## 2. Ordering at dimension at most $9/2$

[OrderedContact](OrderedContact.lean) computes identity minus ordering on a pair as the charge entry times the unit. For side at least two a [single centered difference](OneDerivative.lean) has vanishing same-site block, including hops through the AP seam. At weight at most nine, a pair with two gluinos has at most one difference. Other pairs have at most one gluino. Every triple consists of plain gluinos. The [four colour rotations](ThreeColors.lean) cancel the triple if colours coincide, and distinct colours give zero charge contractions. Four factors cost at least twelve. Consequently [ContactSpace](ContactSpace.lean) gives a scalar independent of links and insertion site before smearing.

[ScalarSmear](ScalarSmear.lean) evaluates the smeared contact at identity links and zero generators. For every scalar prescription $z$ and every word $w$ of these labels,

$$
\operatorname{wordO}(R,z-\operatorname{scalarContact}(R),i,N,w)
=\operatorname{wordVal}(R,z,i,N,w).
$$

[ScalarBridge](ScalarBridge.lean) proves the ordered comparison with derivative loss zero at both masses on the intersection of the supplied label set with weight at most nine. For a single field the tied scalar gives equal ordered expectations across the two masses when the residual vacuum denominator is nonzero. The general label set and comparison of longer words across masses remain open.

## 3. Coupling response and the two original boxes

Use [trajectory (2)–(6)](../../overlap_occupied_trajectory_dec24.md), [periods §§1–2](../../overlap_division_periods_dec24.md) and [vacuum energy (15)](../../overlap_vacuum_energy_zero_dec26.md).
For the original fit at depth $N$, let $c_s,r_s$ denote its centers and radii and $z$ the complex displacement. [RayTangent](RayTangent.lean) bounds every update in the closed trial box by

$$
|\beta_s-c_s|\le r_0/8+(r_s-r_0)/4< r_s,\qquad |z|\le r_0/8 .
$$

At an interior iterate, apply the given ray holomorphy to its tangent line. The $1/400$ contraction sends the error between the iterate and its tangent line to a function with zero derivative at the base point. [CurveFit](CurveFit.lean) passes from the holomorphic iterates to the locally uniform limit. No extra joint differentiability of the input corrections is required. For the fitted reading $b_s(z)=\beta_s(z)-2\kappa$, [FitResponse](FitResponse.lean) and [BareAnalytic](BareAnalytic.lean) give

$$
|b_s(w)-b_s(z)-(w-z)|\le |w-z|/399,\qquad
|b_s'(z)-1|\le 1/399
$$

with the derivative on the open disk. The real slope between two distinct real arguments lies in $[398/399,400/399]$.

[AnchoredFamily](AnchoredFamily.lean) anchors at the left endpoint of the real interval. The bounded nonnegative change preserves the slope in the cutoff and every residual power. Outside the interval the unused trajectory takes its left endpoint value. [FitPartition](FitPartition.lean) uses the actual finite integrals $z_A,z_P$ and a single scalar $W$ real on the interval,

$$
F=e^{-W}z_A(b_N),\qquad F_P=e^{-W}z_P(b_N).
$$

It proves the disk formulas for holomorphic $W$ and the coupling rate when the disk radius $R\le r_0/8$ uniformly, with $0\le\mathrm{lo}<\mathrm{hi}\le R/8$. It does not supply the required physical subtraction or bounds on these functions.

[EveryDepth](EveryDepth.lean) uses a plateau with unit step, $n_0=32\cdot 3^j$, $L_1=3^l$, $l>0$. It constructs the trajectory and the lattices before subsequence selection from fits and signed stationary readings at every depth. For extra depth $K$, compare $(i+lK,N)$ and $(i,N+K)$, priming the latter. [StationaryPrefix](StationaryPrefix.lean) gives

$$
\left|\sum_{\substack{0\le j<K\\\text{stationary levels}}}\Re m'_j
+\frac{3K\log L_1}{\pi^2}\right|\le 2C_g+2C_f+8E .
$$

Here $m'_j$ is a stationary increment. Write $d=3K\log L_1/\pi^2$ and $B=2C_g+2C_f+8E$ as in [MatchedBare](MatchedBare.lean). [PrefixWindow](PrefixWindow.lean) takes $d\ge B+2$, each of the first $K$ correction budgets at most $1/K$ and $C_1=d+B+1$. The remaining [alignment](AlignedLevels.lean) hypotheses are common base, equal shared stationary increments, $r'_{K+s}\le 2r_s$, prefix norm at most $r_0/2$ and common corrections on overlapping real trial boxes. The restricted solution is then inside the first box. For $\mathrm{lo}+C_1\le\delta\le\mathrm{hi}$ the [unique inverse](ShiftInverse.lean) at level $K$ and [restriction](TwoBoxFit.lean) give

$$
1\le \delta-\delta'\le C_1,\qquad
\beta_N(\delta)-2\kappa=\beta'_{N+K}(\delta')-2\kappa .
$$

The inverse displacement differs from the identity in increments by at most $1/398$ times the argument increment. A useful interval requires $\mathrm{lo}+C_1<\mathrm{hi}$. The all-depth fits and common physical correction laws on generated regular and forced histories still require proof.

## 4. Verification

The [source list](sources.tsv) uses the [merged lattice definitions](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/395c63be0acfd2602b7e79d4fc3d637010c98127) and the previous local sources at 0ecafa4d362eb1508e453c683f5a3e1bbaaa321d. The [historical manifest](../../../mass_gap_d01_residual_plus_transfer_20261230/inputs.py) fixes GapOfTheory at 3eff9b49f71c7342e4506a3a77fe5f5326bd45fb. Use the [parent toolchain](../README.md) and the full repository history. Run from the repository root with a new private output directory.

~~~sh
p=n1/research/overlap_adjoint_20261205/SelectedSector/Representatives
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -u -W error "$p/verify.py" --out /new/private/fields
~~~

The optional seed reuses private dependency objects only where every project source in their import closure agrees. Local modules always rebuild. The source check covers 2,453 imported modules and 40 local modules with 190 named declarations. It checks the roster separately from compilation, joint axiom reports and the kernel replay.
