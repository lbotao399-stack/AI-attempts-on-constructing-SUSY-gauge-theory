import ProtectedIntegral.Form

/-! Sum the costs of the struck coordinates, without a product of fixed-order constants. The hard coefficient is read only at the old sample. -/
namespace XuGap.ProtectedIntegral
noncomputable section
open scoped BigOperators

open FrozenLog (square square_scale)
open InteriorJets (fixed fixed_smooth)
open Filter Topology MeasureTheory
open WickJets (priced)
open scoped ContDiff
variable {c d t D B : ℝ} {v : Fin 3 → ℝ} {N : ℕ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : E}
    {f : E → Fin 3 → ℝ} {F : E → ℂ}

open KernelJets (Variation)
variable {ι J : Type} [Fintype ι] {S : Set (ι → ℝ)}

theorem combine (s : Finset J) (f : J → E → ℂ)
    (p : ∀ j ∈ s, priced N u D 1 (f j)) :
    priced N u (s.card*D) 1 (fun w => ∏ j ∈ s, f j w) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (WickJets.constant N u (1:ℂ))
  | @insert j s hj ih =>
    rw [Finset.card_insert_of_notMem hj,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    simp only [Finset.prod_insert hj]
    simpa only [mul_one] using (p j (Finset.mem_insert_self _ _)).mul
      (ih fun i hi => p i (Finset.mem_insert_of_mem hi))

variable (m : Form) (z : S → ℂ) (s : Finset J) (f : J → S → E → ℂ)
    (hd : 0 ≤ D) (hb : 0 ≤ B) (mz : Measurable z)
    (b : ∀ y, m = .exponent → ‖z y‖ ≤ B)
    (mf : ∀ j ∈ s, ∀ w, Measurable (fun y => f j y w))
    (p : ∀ᶠ w in 𝓝 u, ∀ j ∈ s, ∀ y, priced N w D 1 (f j y))

include hd hb mz b mf p in
theorem single :
    Variation N u (speed m N (s.card*D) B) (fun y => amplitude m (z y))
      (fun y w => apply m (z y) (∏ j ∈ s, f j y w)) := by
  have q := mul_nonneg (Nat.cast_nonneg s.card) hd
  have r := speed_nn m N q hb
  refine KernelJets.localVariation r (fun _ => amplitude_nn _ _) (fun w =>
    measured m mz (Finset.measurable_prod s (fun j hj => mf j hj w))) ?_
  filter_upwards [p] with w h y
  exact (factor m (z y) q (b y) (combine s (fun j => f j y)
    (fun j hj => h j hj y))).enlarge r
      (le_mul_of_one_le_right r (KernelJets.energy_one _)) (amplitude_nn _ _) le_rfl

end
end XuGap.ProtectedIntegral
#print axioms XuGap.ProtectedIntegral.combine
#print axioms XuGap.ProtectedIntegral.single
