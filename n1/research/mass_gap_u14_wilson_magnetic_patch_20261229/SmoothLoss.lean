import WilsonPatch.ColdShare

/-!
# Uniformly controlled magnetic curvature has bounded total Wilson energy
-/
noncomputable section
namespace XuGap.MagneticGrid.WilsonPatch
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1550000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 190000
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 (Config Site Link linkMeasure)
open XuGap.ActualNativePhysicalSignMatrix (FullIndex)
variable {S : MagneticScales}
local instance (a : Micro S) : NeZero a.side := ⟨(micro_side a).ne'⟩
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
variable {b : Micro S} {n M : ℕ} [NeZero n] {p : PatchChoice} {K D B β r t : ℝ}
open Real (exp log)



open scoped Matrix.L2OpNorm
open XuGap.ActualFiniteSU2OverlapU01 (fundamental)

theorem bounded_energy {A : Config n} (h : controlled D A) : action A ≤ 8*D^2 := by
  have p : (0:ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have k : Fintype.card (Face n) = 16*n^4 := by
    simp [Face,Site]
    ring
  rw [action,energy_chords]
  refine le_trans (Finset.sum_le_sum (g:=fun _ => (D*(n:ℝ)⁻¹^2)^2/2) ?_) ?_
  · rintro ⟨x,i,j⟩ _
    dsimp only
    split
    · next a =>
      rw [chord,cover_read,norm_sub_rev]
      exact div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (h x i j a.ne) 2) zero_le_two
    positivity
  rw [Finset.sum_const,Finset.card_univ,k,nsmul_eq_mul]
  push_cast
  apply le_of_eq
  field_simp
  ring

theorem curvature_event (K D : ℝ) : ∃ N : ℕ,
    ∀ {S : MagneticScales} {b : Micro S} (z : Column b), budget K z → N ≤ b.side →
    ∀ s : Set (Config b.side), MeasurableSet s → (∀ A ∈ s, controlled D A) →
      share z s ≤ exp (-(b.side:ℝ)^4) := by
  obtain ⟨J,h⟩ := eventually_atTop.1
    ((threshold_diverges K).eventually (eventually_ge_atTop (8*D^2)))
  refine ⟨max J 2,?_⟩
  intro S b z a p s m t
  exact cold_event a (by omega) m fun A u =>
    (bounded_energy (t A u)).trans (h _ (by omega))

#print axioms XuGap.MagneticGrid.WilsonPatch.bounded_energy
#print axioms XuGap.MagneticGrid.WilsonPatch.curvature_event

end XuGap.MagneticGrid.WilsonPatch
