import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Measure

/-!
# A shift that depends on the other coordinates preserves the product measure

Let `S` be a set of coordinates of a product of copies of a group. Multiply every coordinate
in `S` from the left by a function of the coordinates outside `S`. If the measure on the group is
left invariant, then this map preserves the product measure.
-/

set_option autoImplicit false
noncomputable section
namespace YM.CF.Toron
open MeasureTheory
variable {I X : Type*} [Fintype I] [Group X] [MeasurableSpace X] [MeasurableMul₂ X]
variable (μ : Measure X) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]

/-- Multiply the coordinates in `S` by `f`. -/
def skew (S : I → Prop) [DecidablePred S] (f : (I → X) → I → X) (U : I → X) : I → X :=
  fun i => if S i then f U i*U i else U i

theorem skew_preserves (S : I → Prop) [DecidablePred S] (f : (I → X) → I → X) (hf : Measurable f)
    (hl : ∀ U V : I → X, (∀ i, ¬S i → U i=V i) → f U=f V) :
    MeasurePreserving (skew S f) (Measure.pi fun _ : I => μ) (Measure.pi fun _ : I => μ) := by
  classical
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : I => X) (fun i => ¬S i)
  have he : MeasurePreserving e (Measure.pi fun _ : I => μ)
      ((Measure.pi fun _ : {i // ¬S i} => μ).prod (Measure.pi fun _ : {i // ¬¬S i} => μ)) :=
    measurePreserving_piEquivPiSubtypeProd (fun _ : I => μ) (fun i => ¬S i)
  let g : ({i // ¬S i} → X) → ({i // ¬¬S i} → X) → ({i // ¬¬S i} → X) :=
    fun a c j => f (e.symm (a,1)) j.1*c j
  have hg : MeasurePreserving (fun p : ({i // ¬S i} → X)×({i // ¬¬S i} → X) => (id p.1,g p.1 p.2))
      ((Measure.pi fun _ : {i // ¬S i} => μ).prod (Measure.pi fun _ : {i // ¬¬S i} => μ))
      ((Measure.pi fun _ : {i // ¬S i} => μ).prod (Measure.pi fun _ : {i // ¬¬S i} => μ)) := by
    refine (MeasurePreserving.id _).skew_product ?_ (Filter.Eventually.of_forall fun a => ?_)
    · refine measurable_pi_iff.mpr fun j => ?_
      have h1 : Measurable fun p : ({i // ¬S i} → X)×({i // ¬¬S i} → X) => f (e.symm (p.1,1)) j.1 :=
        (measurable_pi_apply j.1).comp (hf.comp (e.symm.measurable.comp (measurable_fst.prodMk measurable_const)))
      exact h1.mul ((measurable_pi_apply j).comp measurable_snd)
    · exact (measurePreserving_pi (fun _ : {i // ¬¬S i} => μ) (fun _ => μ) fun j : {i // ¬¬S i} => measurePreserving_mul_left μ (f (e.symm (a,1)) j.1)).map_eq
  have h := (he.symm e).comp (hg.comp he)
  convert! h using 1
  funext U
  apply e.injective
  simp only [Function.comp_apply,MeasurableEquiv.apply_symm_apply]
  have hU : f (e.symm ((e U).1,1))=f U := by
    apply hl; intro i hi
    change (Equiv.piEquivPiSubtypeProd _ _).symm (_,_) i=_
    simp [Equiv.piEquivPiSubtypeProd,hi,e]
  refine Prod.ext ?_ ?_
  · funext j; change skew S f U j.1=U j.1; unfold skew; rw [if_neg j.2]
  · funext j; change skew S f U j.1=f (e.symm ((e U).1,1)) j.1*U j.1
    unfold skew; rw [if_pos (not_not.mp j.2),hU]
end YM.CF.Toron
end
