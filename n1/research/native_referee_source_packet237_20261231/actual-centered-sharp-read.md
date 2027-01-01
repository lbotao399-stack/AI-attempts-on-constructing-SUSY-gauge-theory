# Actual selected centered sharp read, same-H linearity, strict support, and PointLimit assembly (source-only)

Exact upstream actual broad sources: ActualHalfDisjoinedOSCore432, ActualHalfDisjoinedPeriodBinding432 (actualHalfReflectJoin legal cross-half), ActualHalfDisjoinedCompletedSlab432 (actualCompletedNarrowSlabFromPeriods), ActualHalfDisjoinedCenteredSlabShift432 (actualHalfReadWord, actualHalfDenseRowsEq, actualHalfHeatSlabSandwichRead), ActualHalfDisjoinedTransportedSpectrum432 (literal old lower cone conjugation and actualBroadResidualRead). Selected W is the same outer limit of PeriodicLaws S; actual SmearedLaws from `Words.lawNode V o W d S periods lim`, with `linear_label`, `linear_test` on legal disjoined joins. No premise of a free local operator family independent from W.

## 1. Dense physical read linearity, including zero tests (new native leaf)

A native gap in constructing Fδ directly: actualCompletedNarrowSlabFromPeriods excludes g=0 because its norm proof divides by a nonzero size. This does not restrict the eventual local linear map. The physical zero-profile appended vector is zero by SmearedLaws.linear_test on legal reflected join. More generally all physical vector linearity follows from reflected tests and dense separation; no identification with point fields. Actual generic algebra below only uses the genuine broad physical read. Source uncompiled.

```lean
import ActualHalfDisjoinedCenteredSlabShift432
import ActualHalfDisjoinedFinitePartition432
import ActualHalfDisjoinedTransportedSpectrum432

namespace TargetReconstruction.Reconstruction.ActualSelected.PrePoint
open Paper Complex Filter TargetReconstruction.Periodic TargetReconstruction.Words
open scoped InnerProductSpace SchwartzMap ComplexConjugate Topology
noncomputable section
variable {V H : Type} [AddCommGroup V] [Module ℂ V]
 [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem actualHalfReadSeparates
    (read : (HalfDisjoinedWord (V:=V)→₀ℂ)→ₗ[ℂ] H)
    (dense : DenseRange read) (x : H)
    (hx : ∀ u : HalfDisjoinedWord (V:=V),⟪read (.single u 1),x⟫_ℂ=0) : x=0 := by
  have hlin : (innerSL ℂ x).toLinearMap.comp read=0 := by
    apply Finsupp.lhom_ext
    intro u c
    have hu : ⟪x,read (.single u 1)⟫_ℂ=0 := by
      rw [←inner_conj_symm,hx, map_zero]
    simp only [LinearMap.comp_apply,ContinuousLinearMap.coe_coe,LinearMap.zero_apply]
    rw [←Finsupp.smul_single_one,map_smul,innerSL_apply_apply,inner_smul_right,hu,mul_zero]
  have hl : (innerSL ℂ x : H→ℂ)=fun _=>0 :=
    dense.equalizer (innerSL ℂ x).continuous continuous_const (by
      funext a
      exact LinearMap.congr_fun hlin a)
  exact inner_self_eq_zero.mp (congrFun hl x)

theorem actualHalfReadOneTestLinear
    (o : Ops V) (W : Word V→ℂ) (law : SmearedLaws W)
    (read : (HalfDisjoinedWord (V:=V)→₀ℂ)→ₗ[ℂ] H) (dense : DenseRange read)
    (gram : ∀ a b : HalfDisjoinedWord (V:=V),
      ⟪read (.single a 1),read (.single b 1)⟫_ℂ=W (actualHalfReflect o a.val++b.val))
    (v : V) (f g : Test) (z : ℂ) (w : Word V)
    (hf : HalfDisjoined ((v,f)::w)) (hg : HalfDisjoined ((v,g)::w))
    (hfg : HalfDisjoined ((v,z•f+g)::w)) :
    actualHalfReadWord read ((v,z•f+g)::w)=
      z•actualHalfReadWord read ((v,f)::w)+actualHalfReadWord read ((v,g)::w) := by
  let a : HalfDisjoinedWord (V:=V) := ⟨(v,f)::w,hf⟩
  let b : HalfDisjoinedWord (V:=V) := ⟨(v,g)::w,hg⟩
  let c : HalfDisjoinedWord (V:=V) := ⟨(v,z•f+g)::w,hfg⟩
  rw [show actualHalfReadWord read ((v,z•f+g)::w)=read (.single c 1)
    from actualHalfReadWord_eq read c,
    show actualHalfReadWord read ((v,f)::w)=read (.single a 1)
      from actualHalfReadWord_eq read a,
    show actualHalfReadWord read ((v,g)::w)=read (.single b 1)
      from actualHalfReadWord_eq read b]
  apply sub_eq_zero.mp
  apply actualHalfReadSeparates read dense
  intro u
  rw [inner_sub_right,inner_add_right,inner_smul_right,gram,gram,gram]
  change W (actualHalfReflect o u.val++(v,z•f+g)::w) -
    (z*W (actualHalfReflect o u.val++(v,f)::w)+W (actualHalfReflect o u.val++(v,g)::w))=0
  rw [law.linear_test _ _ _ _ _ _
    (actualHalfReflectJoin o u.2 hf) (actualHalfReflectJoin o u.2 hg),sub_self]

theorem actualHalfReadOneLabelLinear
    (o : Ops V) (W : Word V→ℂ) (law : SmearedLaws W)
    (read : (HalfDisjoinedWord (V:=V)→₀ℂ)→ₗ[ℂ] H) (dense : DenseRange read)
    (gram : ∀ a b : HalfDisjoinedWord (V:=V),
      ⟪read (.single a 1),read (.single b 1)⟫_ℂ=W (actualHalfReflect o a.val++b.val))
    (v v' : V) (f : Test) (z : ℂ) (w : Word V)
    (ha : HalfDisjoined ((v,f)::w)) (hb : HalfDisjoined ((v',f)::w))
    (hc : HalfDisjoined ((z•v+v',f)::w)) :
    actualHalfReadWord read ((z•v+v',f)::w)=
      z•actualHalfReadWord read ((v,f)::w)+actualHalfReadWord read ((v',f)::w) := by
  let a : HalfDisjoinedWord (V:=V) := ⟨(v,f)::w,ha⟩
  let b : HalfDisjoinedWord (V:=V) := ⟨(v',f)::w,hb⟩
  let c : HalfDisjoinedWord (V:=V) := ⟨(z•v+v',f)::w,hc⟩
  rw [show actualHalfReadWord read ((z•v+v',f)::w)=read (.single c 1)
    from actualHalfReadWord_eq read c,
    show actualHalfReadWord read ((v,f)::w)=read (.single a 1)
      from actualHalfReadWord_eq read a,
    show actualHalfReadWord read ((v',f)::w)=read (.single b 1)
      from actualHalfReadWord_eq read b]
  apply sub_eq_zero.mp
  apply actualHalfReadSeparates read dense
  intro u
  rw [inner_sub_right,inner_add_right,inner_smul_right,gram,gram,gram]
  change W (actualHalfReflect o u.val++(z•v+v',f)::w) -
    (z*W (actualHalfReflect o u.val++(v,f)::w)+W (actualHalfReflect o u.val++(v',f)::w))=0
  rw [law.linear_label _ _ _ _ _ _ (actualHalfReflectJoin o u.2 ha),sub_self]

theorem actualHalfReadZeroTest
    (o : Ops V) (W : Word V→ℂ) (law : SmearedLaws W)
    (read : (HalfDisjoinedWord (V:=V)→₀ℂ)→ₗ[ℂ] H) (dense : DenseRange read)
    (gram : ∀ a b : HalfDisjoinedWord (V:=V),
      ⟪read (.single a 1),read (.single b 1)⟫_ℂ=W (actualHalfReflect o a.val++b.val))
    (v : V) (w : Word V) (hw : HalfDisjoined ((v,(0:Test))::w)) :
    actualHalfReadWord read ((v,(0:Test))::w)=0 := by
  have h := actualHalfReadOneTestLinear o W law read dense gram v 0 0 1 w hw hw
    (by simpa using hw)
  simp only [one_smul,add_zero] at h
  exact (add_left_cancel (show actualHalfReadWord read ((v,(0:Test))::w)+
    actualHalfReadWord read ((v,(0:Test))::w)=
    actualHalfReadWord read ((v,(0:Test))::w)+0 from h.symm.trans (add_zero _).symm))

end
end TargetReconstruction.Reconstruction.ActualSelected.PrePoint
```
Last cancellation orientation verify: h is x=x+x, h.symm.trans (add_zero x).symm yields x+x=x+0, then add_left_cancel x. If simp changed h types use `abel` or `linear_combination` in additive group. Native dense inner symmetry may require `rw [←inner_conj_symm]` with explicit argument, or `simpa using congrArg (starRingEnd ℂ) (hx u)`. The `innerSL_apply_apply` lemma is used in actual existing vacuum read; exact namespace available. No compile. Physical linearly combined tests remain valid with support-contained union; premises hf/hg/hfg independently proved by actualHalfAppendSlab, not inferred from general algebra.

## 2. Canonical centered smeared Fδ from the physical narrow B (actual W, not extra map)
For each δ>0 choose integer m≥1 with e=ℓ/(2m)<min(δ/8,1); exact actual finite cell ℓ from PeriodicLaws, independent of label. Let K centered coordinate cube radius e/8 (use a slightly larger support e/4 for all shifts). For g supported in K and nonzero, actualCompletedNarrowSlabFromPeriods produces B_e(v,g) on actual broad H with norm bound C_v e^-K_v size_{r_v}g and literal narrow append. For g=0 set B=0: previous actualHalfReadZeroTest shows exact same append. Define centered physical Fδ(v,g)=T(δ−e)B_e(v,g)T(δ−e), with genuine completed T (equals J residual heat by actualHalfOldSpectrumBinding; contraction). ActualHalfHeatSlabSandwichRead plus move-add yields
 Fδ(v,g) read(w) = actualHalfReadWord read [ (v,shift(−δ e3)g) :: Point.move(−2δ e3) w ].
All supports legal: new row near −δ, tail before −2δ, strict margin δ−e/8>0. Density makes Fδ unique independent e on common support. OneTest/OneLabelLinear above plus actualHalfDenseRowsEq make linearity in label and test separately on support-defined subspace (or on any fixed cutoff map into K). Norm ≤Cδ,v size_{r_v}g, no norm on arbitrary V needed. A single fixed e works for each finite label roster; constants vary label, use finite maximum as needed.

Actual transpose/conjugacy sign: shift target a moves point in +a, so pad by positive T(δ−e−a3), T(δ−e+a3), spatial U(a_sp) and U(−a_sp), as proved from literal same read. Actual old inverse frame yields left target spatial +i momentum and temporal +P0, right minus. Prior derivative source establishes all fixed derivative operator cap in actual norm. Test-side support/strong derivative comparison uses fixed larger K, no extension beyond literal narrow source.

## 3. Point limit on selectors and widths
Choose normalized nonnegative real compact mollifier sequence η_n with radius→0, eventually inside every such K (e depends δ). From the 16-term compact primitive plus fixed-support C^r derivative maps, Fδ(v,η_n) is Cauchy in operator norm, complete BoundedRow H; define Aδ(v) as its limit. For δ≤0 choose Aδ=0 to make total ℝ→V→ₗ[ℂ] BoundedRow H. For δ>0, all map_add/map_smul follow from limits of physical linearity at common eventual support (pointwise eventual equality, use Tendsto.congr' and uniqueness). No independent mollifier choice of states: same Fδ and compact primitives imply any normalized real positive shrinking mollifier yields same Aδ for fixed v, from C^r convergence of convolutions. Native source can use a fixed dyadic bump scale 2^-n and unit normalized mass; no arbitrary net choice needed in Aδ itself.

For d>0, actual positive heat padding of the dense literal centered append gives F_{δ+d}(v,g)=T(d)Fδ(v,g)T(d), on common support (choose both local e independently then overlap). Pass to operator-norm limits, fixed continuous row multiplication, to get exact hA required by actualSelectedKernelPointLimitFromOrderedRead. This is strong operator continuity automatically (norm→strong), but no unheated point state. Actual old spectral factors on positive margins give all strong/norm continuity of translated Aδ via left/right heat-time + spatial residual; bare U only strongly continuous and not differentiated unsandwiched. The earlier completed motion T/U over selected broad H use actual same W compact arbitrary-word continuity and long pair norm (prior peer accepted), not this point limit.

## 4. Strict compact profile read and exact endpoint support (all actual)
For fixed δ>0, each translated centered Fδ row on a compact interior cube has uniform operator-norm convergence after translation (same bound on residual factors by positive heat, ≤1 in empty moment); Riemann sums of g(x)η_n(·−x) with fixed n converge C^r to g*η_n; Fδ linear continuous on fixed support, then n→∞ yields integral of actual translated sharp A width smaller than the slab margin. For arbitrary compact g inside fixed interval (r,l), split into finite tiny profiles with actual splitNode, recenter each piece and choose positive heat ε smaller than support margins. As prior ordered source, positive pad s=l−τ−e,t=τ−r−e maps shift −l and tail −(l−r) exactly. Spatial origin of piece may be arbitrary; translate into actual supported cube and conjugate by actual spatial U. hA allows replacing ε by any requested δ with margins >δ, no endpoint limit.

For each profile g, extended row R(x)=g(x) L(x)Aδ R(x) is continuous on all physical Space: at x inside tsupport, both gaps positive hence actual residual smoothness; outside tsupport g vanishes on neighborhood, so row identically0 irrespective undefined/discontinuous residual choices outside positive domain. Support subset tsupport g, compact. This is exact theorem actualTargetPaddedProfileIntegrable in existing StrictSlabIntegral source; derivative input merely establishes its Aδ. Complex arbitrary g allowed, normalized bumps only used Aδ construction. Actual physical B_i integral is verified on all actual finite read matrix elements, then dense equality as bounded rows (one operator Bochner integral, actual H). Strict chart product finite Fubini, actual physical boundaries from compact extrema (actualOrderedBoundaries raw source); actualStrictCompactReadFromPhysicalSlabs reads same W once. No product of gauge expectations.

## 5. Final four actual PointLimit clauses
Use actualSelectedKernelPointLimitFromOrderedRead (SHA 114c02773c15306daa566126d19c99ac2c79cef4a467940e3466bf895a956920) after substituting this derived A/hA/orderedRead. Exact current source chain already independently peer accepted. 1. limit: ordered compact read -> actualStrictReadFromOrdered (graded occurrence sorting and finite supports) -> actualFullRotatedCompactReads (same W smeared Spin) -> global disjoined integral (finite chart support partitions) -> actualPointValueFromSelectedIntegral for all normalized compact profiles -> pointsOf W agrees off diagonals, literal periodic limit. 2. smooth: actualStrictKernelSmooth uses old cone positive residual C∞ and hA, rotated local chart open cover patches on overlaps by same W, no full-rotation from PointLimit circularity. 3. null_rot: true quotient by actual separated null ideal (not period-null), point null iff smeared null from exact global read and normalized approximants; quotient no further null, map_zero yields. 4. star_rot: actual reflected anti-linear star and Spin Lie intertwining complexification on true quotient, transported exact matrix relation; canonical null zero. The final native record is exactly PointLimit o (pointsOf W) S and requires no additional point data. Existing ActualPrePointCanonicalPointLimit432, ProfileRead and NullQuotient source prove record assembly (NullQuotient first namespace root semantic PASS5, rest uncompiled); physical high same-W generation/period/RP/old-cone/covariance/star remain separately actual source prerequisites, not deduced from this local analytic proof.

This note is concrete source patch for earliest missing same-W linearity and construction/assembly plan. No full native claim: actualHalfReadLinearTest/Label not replayed; finite IBP/norm derivative source uncompiled except older finite Gram/compact/ray/quaternion/null extraction receipts. Physical mathematical local analytic route independently accepted U10/D01 earlier; independent peer of new broad read leaf requested. No score.

## 6. Concrete common native sharp mollifier roster (no new test existence assumption)
Existing ActualPrePointCanonicalPoints432.lean actualProfileAtExists derives normalized real nonnegative compact Schwartz bump at every radius, actualProfileAtMono enlarges radius. Choose one sequence for every label and δ, positive support radius 1/(n+1). Pinned Mathlib/Analysis/SpecificLimits/Basic.lean line69 has tendsto_one_div_add_atTop_nhds_zero_nat. Exact raw candidate, source-only:
```lean
import ActualPrePointCanonicalPoints432
import Mathlib.Analysis.SpecificLimits.Basic
namespace TargetReconstruction.Reconstruction.ActualSelected.PrePoint
open Paper Filter
open scoped Topology
noncomputable section

theorem actualSharpMollifierSequence : ∃ η : ℕ→Test,
    (∀ n, ProfileAt ((1:ℝ)/(n+1)) (0:Space) (η n)) ∧
    (∀ n,η n≠0) ∧
    (∀ r>0,∀ᶠ n in atTop,ProfileAt r (0:Space) (η n)) := by
  classical
  choose η hη using fun n : ℕ=>actualProfileAtExists ((1:ℝ)/(n+1)) (by positivity) (0:Space)
  refine ⟨η,hη,?_,?_⟩
  · intro n hn
    have h := (hη n).2.2
    rw [hn] at h
    simp at h
  · intro r hr
    have ht : Tendsto (fun n : ℕ=> (1:ℝ)/(n+1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [ht.eventually (Iio_mem_nhds hr)] with n hn
    exact actualProfileAtMono (le_of_lt hn) 0 (η n) (hη n)
end
end TargetReconstruction.Reconstruction.ActualSelected.PrePoint
#print axioms TargetReconstruction.Reconstruction.ActualSelected.PrePoint.actualSharpMollifierSequence
```
Scope: no special bump sequence assumption or special label-dependent mollification. Initial n not inside chosen δ cube can assign temporary zero to Fδ(v,η_n) sequence, eventually all valid by this lemma. Since limits only eventual and norm, finite initial arbitrary zero does not affect Aδ. The fixed sequence remains common when deriving label-linear and width compatibility via eventual intersection of support radii. Other profile families only enter final all-profile PointLimit proof supplied by actualPointValueFromSelectedIntegral; no circular choice of η from G.

## 7. Native actual row limit preserves the physical width identity
Once actual Fδ(v,η_n) constructed above, set L δ n v to that physical operator when η_n support inside its allowed cube and 0 otherwise. Cauchy proof is the actual compact primitive, not a generic Gaussian limit. Eventual linearity and width relation are exact dense same-W identities on common support; the following small Lean topology leaf constructs A from L, never assumes A exists. Exact cauchySeq_tendsto_of_complete and tendsto_nhds_unique_of_eventuallyEq verified pinned Mathlib/Topology/UniformSpace/Cauchy.lean 431 and Separation/Hausdorff.lean 187–189. Source-only.
```lean
import ActualPrePointStrictChartRead432
import Mathlib.Topology.UniformSpace.Cauchy
namespace TargetReconstruction.Reconstruction.ActualSelected.PrePoint
open GoT GoT.Theory Filter
open scoped Topology
noncomputable section
variable {V H1 H2 : Type} [AddCommGroup V] [Module ℂ V]
 [NormedAddCommGroup H1] [InnerProductSpace ℂ H1] [CompleteSpace H1]
 [NormedAddCommGroup H2] [InnerProductSpace ℂ H2] [CompleteSpace H2]

theorem actualSharpRowsFromPhysicalMollifierCauchy
    (J : H1≃ₗᵢ[ℂ] H2) (U : PoincareRep H1) (κ : ℝ→Test)
    (L : ℝ→ℕ→V→BoundedRow H2)
    (hc : ∀ δ>0,∀ v,CauchySeq (fun n=>L δ n v))
    (hadd : ∀ δ>0,∀ v w,∀ᶠ n in atTop,L δ n (v+w)=L δ n v+L δ n w)
    (hsmul : ∀ δ>0,∀ z : ℂ,∀ v,∀ᶠ n in atTop,L δ n (z•v)=z•L δ n v)
    (hwidth : ∀ δ>0,∀ d>0,∀ v,∀ᶠ n in atTop,L (δ+d) n v=
      actualHighHeat J U κ d*L δ n v*actualHighHeat J U κ d) :
    ∃ A : ℝ→V→ₗ[ℂ] BoundedRow H2,
      (∀ δ>0,∀ v,Tendsto (fun n=>L δ n v) atTop (𝓝 (A δ v))) ∧
      (∀ δ>0,∀ d>0,∀ v,A (δ+d) v=
        actualHighHeat J U κ d*A δ v*actualHighHeat J U κ d) := by
  classical
  let D := {δ : ℝ // 0<δ}
  choose a ha using fun (δ : D) (v : V)=>cauchySeq_tendsto_of_complete (hc δ.val δ.2 v)
  let Lpositive (δ : D) : V→ₗ[ℂ] BoundedRow H2 where
    toFun := a δ
    map_add' v w := tendsto_nhds_unique_of_eventuallyEq (ha δ (v+w))
      ((ha δ v).add (ha δ w)) (hadd δ.val δ.2 v w)
    map_smul' z v := tendsto_nhds_unique_of_eventuallyEq (ha δ (z•v))
      ((ha δ v).const_smul z) (hsmul δ.val δ.2 z v)
  let A (δ : ℝ) : V→ₗ[ℂ] BoundedRow H2 := if hδ : 0<δ then Lpositive ⟨δ,hδ⟩ else 0
  have hA (δ : ℝ) (hδ : 0<δ) (v : V) :
      Tendsto (fun n=>L δ n v) atTop (𝓝 (A δ v)) := by
    simpa [A,hδ,Lpositive] using ha ⟨δ,hδ⟩ v
  refine ⟨A,hA,?_⟩
  intro δ hδ d hd v
  exact tendsto_nhds_unique_of_eventuallyEq (hA (δ+d) (add_pos hδ hd) v)
    ((tendsto_const_nhds.mul (hA δ hδ v)).mul tendsto_const_nhds)
    (hwidth δ hδ d hd v)
end
end TargetReconstruction.Reconstruction.ActualSelected.PrePoint
#print axioms TargetReconstruction.Reconstruction.ActualSelected.PrePoint.actualSharpRowsFromPhysicalMollifierCauchy
```
This leaf intentionally states actual physical row sequence operations and no PointLimit. In final actual source, L/hc/hadd/hsmul/hwidth are all built by sections 1–3, not independent assumptions. This registers actual Aδ and its hA exactly once; native actualStrictKernel/BoundaryRead consume it. Native syntax remains untested; `κ : ℝ→Test` here GoT.Test from import, no open Paper, so old spectral heat test type exact.

## 8. Remove final point-null operand using the actual prepoint quotient (concrete patch)
Existing actualSelectedKernelPointLimitFromLocalReads takes nullZero on the constructed point kernel. This can be eliminated in favor of actual separated-smeared quotient nondegeneracy, which is true from the actual chosen continuum label quotient before G. The exact source actualSeparatedNullIffPointNull (second namespace ActualPrePointNullQuotient432, uncompiled) and actualValueOfIndexed (ActualPrePointCompactIntegrand432) suffice. Raw leaf:
```lean
theorem actualSelectedPointNullFromSmearedQuotient
    (W : Word V→ℂ) (G : Points V)
    (read : ∀ w,Disjoined w→W w=value G w)
    (smooth : ∀ k v,ContDiffOn ℝ ∞ (fun x=>G k x v) {x | Function.Injective x})
    (hne : ∀ a,actualSeparatedSmearedNull W a→a=0) :
    ∀ a,IsNull G a→a=0 := by
  intro a ha
  apply hne
  apply (actualSeparatedNullIffPointNull W G ?_ ?_ a).2 ha
  · intro k v η hw
    exact (read _ hw).trans (actualValueOfIndexed G v η)
  · intro k x hx v
    exact actualPointValueFromSelectedIntegral W G read smooth x hx v
```
Import ActualPrePointCompactIntegrand432 and ActualPrePointNullQuotient432 (already through current canonical file). In actualSelectedKernelPointLimitFromLocalReads, replace final `nullZero` parameter by `hne : ∀a, actualSeparatedSmearedNull W a→a=0`. After existing actualGlobalChartRead and actualPatchedKernelSmooth, define `have hnull := actualSelectedPointNullFromSmearedQuotient W (actualSelectedPointKernel o J U κ Ωold A) hread hsmooth hne`; feed hnull to actualCanonicalPointLimitFromSelectedIntegral. Propagate hne unchanged through strict/ordered wrappers. Thus no point-derived null condition in the actual ordered physical input chain. This is safe because V is actual separated-W continuum quotient, not any period-null quotient (S uses finite semilinear section; outer W annihilates actual continuum null). If using raw field space instead, hne false and must first quotient, as in prior accepted quotient source. For star_rot, exact actual star intertwiner on this quotient already proved; if only actual separated-smeared null of star difference is supplied, hne immediately gives equality via sub_eq_zero.mp. No independent point premise. Native leaf not compiled.

Independent D01 NARROW ACCEPT §§1–3 (06:54 UTC): dense separation actual Finsupp read/conjugate-first inner; legal reflected W joins supply physical test/label linearity on valid support, zero x=x+x. Centered heat padding yields exact shift−δ and tail−2δ, positive margins, e-independence and eventual common mollifier support, physical hA passes norm limit. No unheated A or independent point premise. Independent U10 NARROW ACCEPT §§4–8: common compact mollifier sequence, norm limit width and label linearity, strict compact translated row integral including outside-support zero without gap assumptions, actual smeared quotient nondeg removes point-null operand. Native unreplayed.
