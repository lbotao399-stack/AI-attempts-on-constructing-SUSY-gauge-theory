import SorClaim

/-!
# Fubini in reflected order for two and four Euclidean slots
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace SmoothProfiles

variable {X : Type} [MeasureSpace X] [SigmaFinite (volume : Measure X)]

theorem take_slot {n : ℕ} (i : Fin (n+1)) {F : (Fin (n+1) → X) → ℂ}
    (h : Integrable F) :
    ((∫ z, F z) = ∫ x : X, ∫ y : Fin n → X, F (i.insertNth x y)) ∧
      ∀ᵐ x : X, Integrable (fun y : Fin n → X => F (i.insertNth x y)) := by
  have a := (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => X) i).symm
  have k := (a.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr h
  rw [← a.integral_comp' F]
  exact ⟨integral_prod _ k,k.prod_right_ae⟩

theorem split_two {F : (Fin 2 → X) → ℂ} (h : Integrable F) :
    (∫ z, F z) = ∫ x, ∫ y, F ![x,y] := by
  have a := (volume_preserving_finTwoArrow X).symm
  have k := (a.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr h
  rw [← a.integral_comp' F]
  refine (integral_prod _ k).trans ?_
  have t (p : X × X) : (MeasurableEquiv.finTwoArrow.symm p : Fin 2 → X) = ![p.1,p.2] := by
    funext j
    fin_cases j <;> rfl
  simp only [Function.comp_def,t]

theorem split_four {F : (Fin 4 → X) → ℂ} (h : Integrable F) :
    (∫ z, F z) = ∫ x, ∫ y, ∫ u, ∫ v, F ![y,x,u,v] := by
  obtain ⟨e,t⟩ := take_slot (1 : Fin 4) h
  rw [e]
  apply integral_congr_ae
  filter_upwards [t] with x hx
  obtain ⟨a,b⟩ := take_slot (0 : Fin 3) hx
  rw [a]
  apply integral_congr_ae
  filter_upwards [b] with y hy
  rw [split_two hy]
  have q (u v : X) :
      (1 : Fin 4).insertNth x ((0 : Fin 3).insertNth y ![u,v]) = ![y,x,u,v] := by
    funext j
    fin_cases j <;> rfl
  simp only [q]

#print axioms SmoothProfiles.take_slot
#print axioms SmoothProfiles.split_two
#print axioms SmoothProfiles.split_four
end SmoothProfiles
