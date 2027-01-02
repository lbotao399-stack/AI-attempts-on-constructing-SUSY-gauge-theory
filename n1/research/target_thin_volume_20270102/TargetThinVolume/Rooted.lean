import TargetThinVolume.Uniform

/-! A marked block can meet many roots. Summing the bound at each root overcounts the total, which is harmless here. No maximum over a volume-dependent roster enters. -/

namespace TargetThinVolume
noncomputable section
open Finset Filter Topology
open TargetReconstruction.Cells TargetReconstruction.Cells.Board TargetThinQuotient
variable {C I : Type} [Fintype C] {k m : ℕ} {w A D r U b ρ R : ℝ} {X M : ℕ → ℝ}
  {G : I → C → Finset (Fin k)} {F : I → C → Finset (Fin m)}
  {α : I → ℝ} {z : Finset I → ℂ} {d : Finset (Fin k) → ℝ}
  {Z v : ℂ}
theorem root_sum {p : I → ℝ} (t : C → I → ℝ)
    (h : ∀ i, p i ≤ ∑ x, t x i)
    (e : ∀ x, ∀ S : Finset I, (∑ i ∈ S, t x i) ≤ b)
    (S : Finset I) : ∑ i ∈ S, p i ≤ Fintype.card C * b := by
  calc
    _ ≤ ∑ i ∈ S, ∑ x, t x i := sum_le_sum fun i _ => h i
    _ = ∑ x, ∑ i ∈ S, t x i := sum_comm
    _ ≤ ∑ _x : C, b := sum_le_sum fun x _ => e x S
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]

theorem rooted (a : ready d w) (p : ∀ i, 0 ≤ α i)
    (h : ∀ S, z S ≠ 0 → exactCover S G ∧ exactCover S F ∧
      ‖z S‖ ≤ (‖Z‖ * U ^ Fintype.card C) * ∏ i ∈ S, α i)
    (t : C → I → ℝ)
    (q : ∀ i, α i * cost d ρ r R G F i ≤ ∑ x, t x i)
    (e : ∀ x, ∀ S : Finset I, (∑ i ∈ S, t x i) ≤ b)
    (f : Tendsto (fun S : Finset I => ∑ T ∈ S.powerset, z T) atTop (𝓝 v)) :
    series C k m w ρ r R U b Z v :=
  ⟨I,G,F,d,α,z,a,p,h,root_sum t q e,f⟩

end
end TargetThinVolume

#print axioms TargetThinVolume.root_sum
#print axioms TargetThinVolume.rooted
