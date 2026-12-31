import ActualLemma11UsedMarginalExtraction432
import Mathlib.MeasureTheory.Integral.Pi

/-! Actual reference frozen Haar and tree/frame/connector labels in
finite Lemma11.1. Read sets select physical keys once, including
zero-likelihood/negative branches; reverse connector same positive
bond key. No unused optional tag is assigned to a component. Exact
finite product measure regroup via measurable sigma-fiber permutation.
Scope: original gauge reference law only. Distinct occupied signed
instruction fields are NOT independent site tags (cyclic proper color
law); their actual separated-set independence and repair read groups
must be bound separately, not appended as individual product factors. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualGeneratedSeedGeometry851 XuGap.Sprint19 XuGap.MagneticGrid
open MeasureTheory
open scoped BigOperators
variable (N M:ℕ+)(L:ℕ)(cutN:Paper.Lattice N)

/-- One literal reference predictor tag per physical site/bond.
First hard2 deterministic relative-tree convention creates no
additional physical noise tag. -/
inductive ActualReferenceTag (M:ℕ+) where
  | tree (y:NativeSite M.val)
  | frame (y:NativeSite M.val)
  | connector (y:NativeSite M.val)(μ:Fin 4)
  deriving DecidableEq,Fintype

abbrev ActualReferenceKey (N M:ℕ+):=FineLink N⊕ActualReferenceTag M

def actualReferenceAnchor (k:ActualReferenceKey N M):NativeSite M.val:=
  match k with
  | .inl e=>compoundNativeParent N M L cutN e.1
  | .inr (.tree y)=>y
  | .inr (.frame y)=>y
  | .inr (.connector y _)=>y

variable {Seed K Optional : Type}[DecidableEq Seed][DecidableEq K][DecidableEq Optional]
variable (S:ActualFiniteGasSelection (Seed:=Seed) (K:=K) (Optional:=Optional))
variable (D:ActualSelectedGasKey S→ActualOutputDecoratedRead N M)
variable (read:ActualSelectedGasKey S→Finset (ActualReferenceKey N M))

def actualUsedReferenceKeys:Finset (ActualReferenceKey N M):=
  Finset.univ.biUnion read

theorem actualReferenceOwnerWitness (k:actualUsedReferenceKeys N M S read):
    ∃v,k.1∈read v:=by
  classical
  obtain ⟨v,_,hv⟩:=Finset.mem_biUnion.mp k.2
  exact ⟨v,hv⟩

def actualReferenceOccurrence (k:actualUsedReferenceKeys N M S read):ActualSelectedGasKey S:=
  Classical.choose (actualReferenceOwnerWitness N M S read k)

theorem actualReferenceOccurrence_mem (k:actualUsedReferenceKeys N M S read):
    k.1∈read (actualReferenceOccurrence N M S read k):=
  Classical.choose_spec (actualReferenceOwnerWitness N M S read k)

def actualReferenceComponent (k:actualUsedReferenceKeys N M S read):
    ActualPhysicalComponent N M L cutN S D:=
  actualPhysicalComponentOf N M L cutN S D (actualReferenceOccurrence N M S read k)

/-- All occurrences reading the SAME actual frozen link/physical tag
must be in its one true projected graph component. Actual shared
positive reference key anchor is retained by all possible branch
reads even if likelihood equals one/zero. -/
theorem actualReferenceComponent_exact
    (hRead:∀v k,k∈read v→actualReferenceAnchor N M L cutN k∈
      projectedDecoratedSupport N M L cutN (D v))
    (k:actualUsedReferenceKeys N M S read)(v:ActualSelectedGasKey S)(hv:k.1∈read v):
    actualReferenceComponent N M L cutN S D read k=
      actualPhysicalComponentOf N M L cutN S D v:=by
  apply (actualPhysicalComponentOf_exact N M L cutN S D _ _).mpr
  exact actualProjectedSharedRead_join N M L cutN D _ _
    (actualReferenceAnchor N M L cutN k.1)
    (hRead _ _ (actualReferenceOccurrence_mem N M S read k)) (hRead v _ hv)

section ProductMeasure
variable {C : Type}[Fintype C]
variable {Fib:C→Type*}[∀c,Fintype (Fib c)]
variable (X:∀c,Fib c→Type*)[∀c i,MeasurableSpace (X c i)]
variable (μ:∀c i,Measure (X c i))[∀c i,SigmaFinite (μ c i)]

/-- Exact dependent finite product measure uncurry, proved on scalar
coordinate rectangles. This handles heterogeneous tag and Haar
fibers without assuming independent interacting fields. -/
theorem actualComponentUncurryMeasure:
    MeasurePreserving (MeasurableEquiv.piCurry X).symm
      (Measure.pi (fun c=>Measure.pi (μ c)))
      (Measure.pi (fun i:(Σc,Fib c)=>μ i.1 i.2)):=by
  classical
  refine ⟨(MeasurableEquiv.piCurry X).symm.measurable,?_⟩
  symm
  apply Measure.pi_eq
  intro s hs
  rw [MeasurableEquiv.map_apply]
  have he: (MeasurableEquiv.piCurry X).symm ⁻¹' Set.pi Set.univ s=
      Set.pi Set.univ (fun c=>Set.pi Set.univ (fun i=>s ⟨c,i⟩)):=by
    ext x
    simp only [Set.mem_preimage,MeasurableEquiv.coe_piCurry_symm,Set.mem_pi,Set.mem_univ,true_implies]
    constructor
    · intro h c i; exact h ⟨c,i⟩
    · intro h i; exact h i.1 i.2
  rw [he,Measure.pi_pi]
  simp_rw [Measure.pi_pi,Fintype.prod_sigma]

/-- Original reference product over actually used key fibers. Formula
is exact even for empty fibers (unique empty tuple, unit product).
Fubini uses actual product measures only, never a purported Gaussian
independence before the selected covariance proof. -/
theorem actualComponentReferenceIntegral
    (f:∀c,(∀i:Fib c,X c i)→ℂ):
    (∫x:∀j:(Σc,Fib c),X j.1 j.2,
        ∏c,f c (fun i=>x ⟨c,i⟩) ∂Measure.pi (fun j=>μ j.1 j.2))=
      ∏c,∫y:(∀i:Fib c,X c i),f c y ∂Measure.pi (μ c):=by
  classical
  let g:=fun x:(∀j:(Σc,Fib c),X j.1 j.2)=>∏c,f c (fun i=>x ⟨c,i⟩)
  rw [←(actualComponentUncurryMeasure X μ).integral_comp' g]
  exact integral_fintype_prod_eq_prod (fun c y=>f c y)

end ProductMeasure

section ActualGaussianIntegral
local instance : DecidableEq (ActualPhysicalComponent N M L cutN S D) := Classical.decEq _
variable {I G R : Type}[Fintype I][DecidableEq I][Fintype G][DecidableEq G][Fintype R]
variable (site:G→FSite N)(zread:ActualSelectedGasKey S→Finset I)

/-- Each actual local even coefficient function is evaluated on its
true used covariance fiber, with frozen Haar and tags held fixed.
After the full used marginal extraction and exact density identity,
finite product Fubini is now on actual independent Gaussian blocks,
not on original interacting gauge fields. -/
theorem actualPhysicalUsedGaussianIntegral
    (w:Windows I G)(A:Rows G R)
    (hW:∀v i,i∈zread v→∀g,g∈w.patch i→site g∈(D v).fine.windowReads)
    (hCov:(w.cov A).PosDef)(b:ℂ)(hb:0<b.re)
    (f:∀c:ActualPhysicalComponent N M L cutN S D,
      ({i:actualSelectedUsedCoordinates zread //
        actualPhysicalUsedComponent N M L cutN S D zread i=c}→ℝ)→ℂ):
    let U:=actualSelectedUsedCoordinates zread
    let Cov:=(actualUsedCoordinateWindow w U).cov A
    let p:=actualPhysicalUsedComponent N M L cutN S D zread
    (∫z:U→ℝ,actualComplexDensity Cov⁻¹ b z*
      ∏c:ActualPhysicalComponent N M L cutN S D,f c (fun i=>z i.1))=
    ∏c:ActualPhysicalComponent N M L cutN S D,
      ∫z:{i:U // p i=c}→ℝ,actualComplexDensity ((Cov.toSquareBlock p c)⁻¹) b z*f c z:=by
  classical
  intro U Cov p
  let e:=Equiv.sigmaFiberEquiv p
  let localF:=fun c (z:{i:U // p i=c}→ℝ)=>actualComplexDensity ((Cov.toSquareBlock p c)⁻¹) b z*f c z
  have he:∀z:U→ℝ,actualComplexDensity Cov⁻¹ b z*
      (∏c:ActualPhysicalComponent N M L cutN S D,f c (fun i=>z i.1))=
      ∏c:ActualPhysicalComponent N M L cutN S D,localF c (fun i=>z i.1):=by
    intro z
    change actualComplexDensity Cov⁻¹ b z*_ = _
    rw [actualComplexDensity,actualPhysicalUsedGaussianDensity N M L cutN S D site zread w A hW hCov b hb z]
    rw [←Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro c _
    dsimp only [localF, actualComplexDensity]
    convert rfl
  simp_rw [he]
  have hp:=volume_measurePreserving_piCongrLeft (fun _ : U=>ℝ) e
  rw [←hp.integral_comp']
  have hcomp : ∀ x : (j : Σ c, {i : U // p i = c}) → ℝ,
      (∏ c, localF c (fun i => MeasurableEquiv.piCongrLeft (fun _ : U => ℝ) e x i.1)) =
      ∏ c, localF c (fun i => x ⟨c, i⟩) := by
    intro x; apply Finset.prod_congr rfl; intro c _; congr 1; funext i
    have h1 := Equiv.piCongrLeft_apply_apply (fun _ : U => ℝ) e x ⟨c, i⟩
    exact h1
  simp_rw [hcomp]
  exact actualComponentReferenceIntegral (Fib := fun c => {i : U // p i = c}) (fun _ _=>ℝ) (fun _ _=>volume) localF

end ActualGaussianIntegral

section ActualReferenceMeasure
variable (TagValue:ActualReferenceTag M→Type)[∀t,MeasurableSpace (TagValue t)]
variable (tagLaw:∀t,Measure (TagValue t))[∀t,IsProbabilityMeasure (tagLaw t)]

/-- Actual frozen group value and true selected reference tag alphabet.
The tag law is pre-eligibility normalized; actual likelihood remains
inside component factor, not in this reference product. -/
def actualReferenceValue (k:ActualReferenceKey N M):Type:=match k with
  | .inl _=>Paper.SU2
  | .inr t=>TagValue t

instance (k:ActualReferenceKey N M):MeasurableSpace (actualReferenceValue N M TagValue k):=by
  cases k
  · exact inferInstanceAs (MeasurableSpace Paper.SU2)
  · exact inferInstanceAs (MeasurableSpace (TagValue _))

def actualReferenceMeasure (k:ActualReferenceKey N M):
    Measure (actualReferenceValue N M TagValue k):=match k with
  | .inl _=>Paper.haar
  | .inr t=>tagLaw t

instance (k:ActualReferenceKey N M):IsProbabilityMeasure
    (actualReferenceMeasure N M TagValue tagLaw k):=by
  cases k
  · exact inferInstanceAs (IsProbabilityMeasure Paper.haar)
  · exact inferInstanceAs (IsProbabilityMeasure (tagLaw _))

abbrev UsedRef:=actualUsedReferenceKeys N M S read

def actualUsedReferenceValue (k:UsedRef N M S read):Type:=actualReferenceValue N M TagValue k.1
instance (k:UsedRef N M S read):MeasurableSpace (actualUsedReferenceValue N M S read TagValue k):=
  inferInstanceAs (MeasurableSpace (actualReferenceValue N M TagValue k.1))
def actualUsedReferenceMeasure (k:UsedRef N M S read):
    Measure (actualUsedReferenceValue N M S read TagValue k):=actualReferenceMeasure N M TagValue tagLaw k.1
instance (k:UsedRef N M S read):IsProbabilityMeasure
    (actualUsedReferenceMeasure N M S read TagValue tagLaw k):=
  inferInstanceAs (IsProbabilityMeasure (actualReferenceMeasure N M TagValue tagLaw k.1))

/-- Physical actual reference fibers (on used keys only). After the
same conditional selected Gaussian integration, each local component
value depends on its own fiber by the actual completion theorem.
Here that actual value is integrated against original reference law. -/
theorem actualPhysicalReferenceFiberIntegral
    (f:∀c:ActualPhysicalComponent N M L cutN S D,
      (∀i:{i:UsedRef N M S read // actualReferenceComponent N M L cutN S D read i=c},
        actualUsedReferenceValue N M S read TagValue i.1)→ℂ):
    (∫x:∀i:UsedRef N M S read,actualUsedReferenceValue N M S read TagValue i,
      ∏c:ActualPhysicalComponent N M L cutN S D,f c (fun i=>x i.1)
      ∂Measure.pi (actualUsedReferenceMeasure N M S read TagValue tagLaw))=
    ∏c:ActualPhysicalComponent N M L cutN S D,
      ∫x:(∀i:{i:UsedRef N M S read // actualReferenceComponent N M L cutN S D read i=c},
        actualUsedReferenceValue N M S read TagValue i.1),f c x
        ∂Measure.pi (fun i=>actualUsedReferenceMeasure N M S read TagValue tagLaw i.1):=by
  classical
  let p:=actualReferenceComponent N M L cutN S D read
  let e:=Equiv.sigmaFiberEquiv p
  let X:=actualUsedReferenceValue N M S read TagValue
  let μ:=actualUsedReferenceMeasure N M S read TagValue tagLaw
  let g:=fun x:(∀i:UsedRef N M S read,X i)=>∏c,f c (fun i=>x i.1)
  have hp:=measurePreserving_piCongrLeft (α:=X) μ e
  change (∫x,g x ∂Measure.pi μ)=_
  rw [←hp.integral_comp' g]
  have hcomp : ∀ x : (j : Σ c, {i : UsedRef N M S read // p i = c}) → X (e j),
      g (MeasurableEquiv.piCongrLeft X e x) = ∏ c, f c (fun i => x ⟨c, i⟩) := by
    intro x; apply Finset.prod_congr rfl; intro c _; congr 1; funext i
    exact Equiv.piCongrLeft_apply_apply X e x ⟨c, i⟩
  simp_rw [hcomp]
  exact actualComponentReferenceIntegral (Fib := fun c => {i : UsedRef N M S read // p i = c}) (fun _ i => X i.1) (fun _ i => μ i.1) f

/-- Unused literal reference keys integrate to one by THEIR actual
pre-eligibility reference product. This is not a statement about
unused coordinates of the interacting physical field. -/
theorem actualUnusedReferenceMass:
    (Measure.pi (fun k:{k:ActualReferenceKey N M // k∉actualUsedReferenceKeys N M S read}=>
      actualReferenceMeasure N M TagValue tagLaw k.1)) Set.univ=1:=by
  rw [Measure.pi_univ]
  simp

end ActualReferenceMeasure
end Step17Source.Occupied.HardTwo
