import ToVKClaim
import FdSharpWeight
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Standard four-dimensional Lebesgue measure in time and three spatial coordinates. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open GoT GoT.Theory OsReflection FieldReconstruction
namespace GapWords

def coordinates : (ℝ × (Fin 3 → ℝ)) ≃ᵐ E4 :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).symm.trans
    (EuclideanSpace.measurableEquiv (Fin 4)).symm

theorem volume_coordinates : MeasurePreserving coordinates := by
  have u := MeasurePreserving.comp (MeasurePreserving.symm _ (EuclideanSpace.volume_preserving_measurableEquiv (Fin 4)))
    (volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).symm
  exact u

theorem coordinates_eq (t : ℝ) (y : Fin 3 → ℝ) :
    coordinates (t,y) = planeEmbed y + clock t := by
  have h : coordinates (t,y) =
      (WithLp.equiv 2 (Fin 4 → ℝ)).symm (Fin.cons t y) := by
    simp only [coordinates,MeasurableEquiv.trans_apply,MeasurableEquiv.piFinSuccAbove_symm_apply,
      Fin.insertNthEquiv,Equiv.coe_fn_mk,Fin.insertNth_zero,Fin.zero_succAbove,cast_eq]
    rfl
  rw [h]
  ext i
  cases i using Fin.cases with
  | zero =>
    rw [PiLp.add_apply,embed_zero,clock_component,zero_add]
    change Fin.cons (α := fun _ : Fin 4 => ℝ) t y 0 = t
    rw [Fin.cons_zero]
  | succ i =>
    simp only [PiLp.add_apply,embed_succ,clock,PiLp.smul_apply,EuclideanSpace.single_apply,
      Fin.succ_ne_zero,ite_false,smul_zero,add_zero]
    change Fin.cons (α := fun _ : Fin 4 => ℝ) t y i.succ = y i
    rw [Fin.cons_succ]

theorem disintegrate (g : E4 → ℂ) (e : Integrable g) :
    Integrable (fun t => ∫ y, g (planeEmbed y + clock t)) ∧
      (∫ x, g x) = ∫ t, ∫ y, g (planeEmbed y + clock t) := by
  have h := (volume_coordinates.integrable_comp_emb coordinates.measurableEmbedding).mpr e
  have k := volume_coordinates.integral_comp' g
  rw [Measure.volume_eq_prod] at h k
  change Integrable (fun x => g (coordinates x)) (volume.prod volume) at h
  rw [← k,integral_prod _ h]
  refine ⟨(show Integrable (fun t => ∫ y, g (planeEmbed y + clock t)) from by
    simpa only [Function.comp_apply,coordinates_eq] using h.integral_prod_left), ?_⟩
  simp only [Function.comp_apply,coordinates_eq]

#print axioms GapWords.coordinates
#print axioms GapWords.volume_coordinates
#print axioms GapWords.coordinates_eq
#print axioms GapWords.disintegrate
end GapWords
