import LocalBounds.StressWindow
/-! Locality and conservation fix the charge commutator at large
radius. No translation generator is identified in this step. -/
noncomputable section
open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate ContDiff
namespace XuGap
open Compose Continuum
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 165000
set_option maxRecDepth 5000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {g : Generators m}
    {Λ : Type*} {φ : Fields m hookTests Λ} {C : Currents φ} {A B : Ops D}
    {r : ℝ}

def Compose.stressCut (C : Currents φ) (R : ℝ) (j : Fin 4) : Ops D :=
  C.T j 0 (Hook.χ R * wardTest 1 one_pos)

theorem Compose.stress_fix (cons : Hook.Conserved C.T) (hr : 0 < r)
    (ha : A ∈ φ.localAlgebra (box (r/4))) :
    Hook.StressAction (fun j k => (Hook.bracket A).comp (C.T j k))
      (fun j => Hook.bracket A (C.T j 0 (Hook.χ r * wardTest r hr))) r := by
  refine Hook.stress_from_one (ρ:=r/4) hr (by linarith)
    (fun j k => Currents.local_read ha (C.evenT j k)) ?_ ?_
  · intro j f hf
    simp only [LinearMap.comp_apply,← map_sum,cons j f hf,map_zero]
  · exact ⟨wardTime r hr,wardTest r hr,(wardBump r hr).contDiff_normed,
      ward_support hr le_rfl,(wardBump r hr).integral_normed,fun _ => rfl,fun _ => rfl⟩

theorem Compose.stress_stable (cons : Hook.Conserved C.T) (hr : 0 < r)
    (ha : A ∈ φ.localAlgebra (box (r/4))) :
    ∀ᶠ R : ℝ in atTop, ∀ j, Hook.bracket A (stressCut C R j) =
      Hook.bracket A (C.T j 0 (Hook.χ r * wardTest r hr)) := by
  filter_upwards [eventually_gt_atTop (2*r),eventually_ge_atTop (1:ℝ)] with R hR h1
  exact stress_fix cons hr ha R (zero_lt_one.trans_le h1) hR (wardTime 1 one_pos)
    (wardBump 1 one_pos).contDiff_normed (ward_support one_pos h1)
    (wardBump 1 one_pos).integral_normed (wardTest 1 one_pos) (fun _ => rfl)

#print axioms XuGap.Compose.stress_fix
#print axioms XuGap.Compose.stress_stable
end XuGap
