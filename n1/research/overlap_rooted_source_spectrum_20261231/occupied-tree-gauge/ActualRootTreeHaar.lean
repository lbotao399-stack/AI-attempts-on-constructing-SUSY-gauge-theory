import ActualRootTree
import ActualHardTwoMarks

/-! Exact actual Haar root fixing. Keep the ORIGINAL tree-link Haar
coordinates, and use their path frame to shear ONLY free held links.
This is not an unjustified field-dependent Haar-preserving gauge map.
The physical Wilson law is preserved as one complete joint weight. -/
namespace Step17Source.Occupied.HardTwo
noncomputable section
open Classical Matrix Complex MeasureTheory
open scoped BigOperators
variable (N : ℕ+)

def treeMeasure : Measure (TreeField N) := Measure.pi fun _=>Paper.haar
def freeMeasure : Measure (FreeField N) := Measure.pi fun _=>Paper.haar

instance : IsProbabilityMeasure (treeMeasure N) := by unfold treeMeasure; infer_instance
instance : IsProbabilityMeasure (freeMeasure N) := by unfold freeMeasure; infer_instance

def splitTree : RField N ≃ᵐ TreeField N × FreeField N :=
  MeasurableEquiv.piEquivPiSubtypeProd (fun _ : RIndex N=>Paper.SU2)
    (fun e=>rootTree N e.val)

theorem splitTree_preserving :
    MeasurePreserving (splitTree N) (rMeasure N) ((treeMeasure N).prod (freeMeasure N)) :=
  measurePreserving_piEquivPiSubtypeProd (fun _ : RIndex N=>Paper.haar) (fun e=>rootTree N e.val)

def joinTree (T : TreeField N) (F : FreeField N) : RField N :=
  (splitTree N).symm (T,F)

theorem joinTree_at_tree (T : TreeField N) (F : FreeField N) (e : RIndex N)
    (h : rootTree N e.val) : joinTree N T F e=T ⟨e,h⟩ := by
  have he := congrArg (fun p : TreeField N×FreeField N=>p.1 ⟨e,h⟩)
    ((splitTree N).apply_symm_apply (T,F))
  exact he

theorem joinTree_at_free (T : TreeField N) (F : FreeField N) (e : RIndex N)
    (h : ¬rootTree N e.val) : joinTree N T F e=F ⟨e,h⟩ := by
  have he := congrArg (fun p : TreeField N×FreeField N=>p.2 ⟨e,h⟩)
    ((splitTree N).apply_symm_apply (T,F))
  exact he

/-- True root-fixed fibre with all actual internal tree edges set to 1.
Every selected first link is tree; the selected second links are V. -/
def treeSlice (F : FreeField N) (V : Paper.GaugeField N) : Paper.GaugeField (N*2) :=
  restore N (joinTree N (fun _=>1) F) V

theorem treeSlice_at_tree (F : FreeField N) (V : Paper.GaugeField N)
    (e : FineLink N) (h : rootTree N e) : treeSlice N F V e=1 := by
  let i := (treeIndex N e h).val
  change restore N (joinTree N (fun _=>1) F) V i.val=1
  unfold restore
  rw [hardTwo_inverse_held,joinTree_at_tree _ _ _ _ h]

theorem treeSlice_at_second (F : FreeField N) (V : Paper.GaugeField N)
    (e : CoarseLink N) : treeSlice N F V (secondLink N e)=V e := by
  unfold treeSlice restore
  rw [hardTwo_inverse_second,joinTree_at_tree _ _ _ _ (first_rootTree N e)]
  simp

theorem treeSlice_at_free (F : FreeField N) (V : Paper.GaugeField N)
    (e : FreeIndex N) : treeSlice N F V e.val.val=F e := by
  unfold treeSlice restore
  rw [hardTwo_inverse_held,joinTree_at_free _ _ _ _ e.property]

def freeRotate (T : TreeField N) (F : FreeField N) : FreeField N :=
  fun e=>treeFrame N T e.val.val.1*F e*(treeFrame N T (e.val.val.1+Paper.unitStep e.val.val.2))⁻¹

def freeUnrotate (T : TreeField N) (F : FreeField N) : FreeField N :=
  fun e=>(treeFrame N T e.val.val.1)⁻¹*F e*(treeFrame N T (e.val.val.1+Paper.unitStep e.val.val.2))

def treeShear : (TreeField N×FreeField N) ≃ᵐ (TreeField N×FreeField N) where
  toEquiv := {
    toFun := fun p=>(p.1,freeRotate N p.1 p.2)
    invFun := fun p=>(p.1,freeUnrotate N p.1 p.2)
    left_inv := by
      intro p; ext e
      · rfl
      · simp [freeUnrotate,freeRotate,mul_assoc]
    right_inv := by
      intro p; ext e
      · rfl
      · simp [freeUnrotate,freeRotate,mul_assoc] }
  measurable_toFun := measurable_fst.prodMk (measurable_pi_iff.mpr fun e=>
    (((treeFrame_measurable N _).comp measurable_fst).mul
      ((measurable_pi_apply e).comp measurable_snd)).mul
      (((treeFrame_measurable N _).comp measurable_fst).inv))
  measurable_invFun := measurable_fst.prodMk (measurable_pi_iff.mpr fun e=>
    ((((treeFrame_measurable N _).comp measurable_fst).inv).mul
      ((measurable_pi_apply e).comp measurable_snd)).mul
      ((treeFrame_measurable N _).comp measurable_fst))

/-- Conditional gauge shear preserves bare product Haar. In particular,
no Jacobian depending on the coarse field or the fermion Pfaffian. -/
theorem treeShear_preserving : MeasurePreserving (treeShear N)
    ((treeMeasure N).prod (freeMeasure N)) ((treeMeasure N).prod (freeMeasure N)) := by
  change MeasurePreserving (fun p : TreeField N×FreeField N => (p.1,freeRotate N p.1 p.2)) _ _
  apply (MeasurePreserving.id (treeMeasure N)).skew_product
    (μc:=freeMeasure N) (μd:=freeMeasure N) (g:=freeRotate N)
  · unfold freeRotate
    exact measurable_pi_iff.mpr fun e=>
      (((treeFrame_measurable N _).comp measurable_fst).mul
        ((measurable_pi_apply e).comp measurable_snd)).mul
        (((treeFrame_measurable N _).comp measurable_fst).inv)
  · apply Filter.Eventually.of_forall
    intro T
    exact (measurePreserving_pi (fun _ : FreeIndex N=>Paper.haar) (fun _=>Paper.haar)
      (f:=fun e u=>treeFrame N T e.val.val.1*u*(treeFrame N T
        (e.val.val.1+Paper.unitStep e.val.val.2))⁻¹)
      (fun e=>(Paper.haar_right _).comp (measurePreserving_mul_left Paper.haar _))).map_eq

/-- A tree frame fixes all actual coarse roots, so the original two-hop
constraint is preserved exactly, including all gauge fields off support. -/
theorem treeFrame_fermionLinks (T : TreeField N) (U : Paper.GaugeField (N*2)) :
    Paper.fermionLinks (Paper.gaugeTransform (treeFrame N T) U)=Paper.fermionLinks U := by
  rw [Paper.links_gauge]
  funext e
  unfold Paper.gaugeTransform
  simp [treeFrame_root]

/-- The field-dependent gauge transform is exactly the true root-fixed
slice of the new free coordinates, with no change of the held V. -/
theorem actual_treeSlice_gauge (T : TreeField N) (F : FreeField N)
    (V : Paper.GaugeField N) :
    Paper.gaugeTransform (treeFrame N T) (restore N (joinTree N T F) V)=
      treeSlice N (freeRotate N T F) V := by
  apply (hardTwoEquiv N).injective
  apply Prod.ext
  · funext e
    simp only [hardTwo_held]
    by_cases h : rootTree N e.val
    · rw [treeSlice_at_tree N _ _ _ h]
      unfold Paper.gaugeTransform restore
      rw [hardTwo_inverse_held N _ _ e,joinTree_at_tree N T F e h,
        treeFrame_step N T e.val h]
      simp only [treeIndex]
      group
    · rw [treeSlice_at_free N _ _ ⟨e,h⟩]
      unfold Paper.gaugeTransform restore
      rw [hardTwo_inverse_held N _ _ e,joinTree_at_free N T F e h]
      rfl
  · simp only [hardTwo_coarse,treeFrame_fermionLinks,hardTwo_inverse_coarse,treeSlice]

end
end Step17Source.Occupied.HardTwo
