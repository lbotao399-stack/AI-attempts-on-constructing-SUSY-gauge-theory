import SkrFields

/-!
# A compactly supported two-variable integral and its weak matrix elements
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace SmoothProfiles

open Recon PointProfiles
variable {κ : ℝ → Test} {r d : ℝ} {m : ℕ}
variable {w : Window} {f : Probe w} {g : Test}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def assemble (f : Test) (V : E4 → E4 → H) : H :=
  letI : MeasurableSpace E4 := EuclideanSpace.instMeasurableSpaceReal (Fin 4)
  ∫ z : E4 × E4, (conj (f z.1) * f z.2) • V z.1 z.2
    ∂(volume : Measure E4).prod (volume : Measure E4)

theorem assemble_right (f : Probe w) {V : E4 → E4 → H}
    (c : Continuous fun z : E4 × E4 => V z.1 z.2) (v : H) :
  letI : MeasurableSpace E4 := EuclideanSpace.instMeasurableSpaceReal (Fin 4)
  ⟪v,assemble f.f V⟫_ℂ = ∫ x, conj (f.f x) * ∫ y, f.f y * ⟪v,V x y⟫_ℂ := by
  letI : MeasurableSpace E4 := EuclideanSpace.instMeasurableSpaceReal (Fin 4)
  let F := fun z : E4 × E4 => (conj (f.f z.1) * f.f z.2) • V z.1 z.2
  have cF : Continuous F := by
    exact (((f.f.continuous.comp continuous_fst).star).mul
      (f.f.continuous.comp continuous_snd)).smul c
  have aF : HasCompactSupport F := by
    refine HasCompactSupport.intro (IsCompact.prod f.compact f.compact) fun z hz => ?_
    by_cases h : z.1 ∈ tsupport f.f
    · have t : z.2 ∉ tsupport f.f := fun he => hz ⟨h,he⟩
      simp [F,image_eq_zero_of_nmem_tsupport t]
    simp [F,image_eq_zero_of_nmem_tsupport h]
  have j : Integrable F ((volume : Measure E4).prod (volume : Measure E4)) :=
    cF.integrable_of_hasCompactSupport aF
  rw [assemble,← integral_inner j,integral_prod _ (j.const_inner v)]
  simp only [F,inner_smul_right,mul_assoc,integral_const_mul]

theorem assemble_left (f : Probe w) {V : E4 → E4 → H}
    (c : Continuous fun z : E4 × E4 => V z.1 z.2) (v : H) :
  letI : MeasurableSpace E4 := EuclideanSpace.instMeasurableSpaceReal (Fin 4)
  ⟪assemble f.f V,v⟫_ℂ = ∫ x, f.f x * ∫ y, conj (f.f y) * ⟪V x y,v⟫_ℂ := by
  letI : MeasurableSpace E4 := EuclideanSpace.instMeasurableSpaceReal (Fin 4)
  rw [← inner_conj_symm,assemble_right f c]
  refine @conjugate_integral E4 _ _ _ _ (fun x => ?_)
  rw [map_mul,starRingEnd_self_apply]
  congr 1
  refine @conjugate_integral E4 _ _ _ _ (fun y => ?_)
  rw [map_mul,inner_conj_symm]

#print axioms SmoothProfiles.assemble
#print axioms SmoothProfiles.assemble_right
#print axioms SmoothProfiles.assemble_left
end SmoothProfiles
