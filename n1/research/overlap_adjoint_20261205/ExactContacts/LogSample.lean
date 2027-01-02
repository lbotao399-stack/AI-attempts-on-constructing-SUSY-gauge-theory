import ExactContacts.LogCharge

/-!
# A uniform trial bound for the truncated inverse moment after the penalty
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01
open LatticeGap
namespace ExactContacts.Fluctuation

variable {n : ℕ} [NeZero n] {d k J : ℕ} {a β R : ℝ}

variable {r η α : ℝ} {m k K : ℕ} {F : Config n → ℂ}

def charged (d : ℕ) (r η α : ℝ) (F : Config n → ℂ) (P : Config n → ℝ) (U : Config n) :=
  severity d * shortfall r η (F U) - α * P U

omit [NeZero n] in
theorem charged_cont (d : ℕ) (r α : ℝ) (t : 0 < η) (c : Continuous F)
    {P : Config n → ℝ} (v : Continuous P) : Continuous (charged d r η α F P) :=
  (continuous_const.mul ((shortfall_cont _ t).comp c)).sub (continuous_const.mul v)

omit [NeZero n] in
theorem charged_local {P : Config n → ℝ} {s : Finset (Link n)} (d : ℕ) (r η α : ℝ)
    (f : Supported s F) (b : ∀ U V, (∀ l ∈ s, U l = V l) → P U = P V) :
    ∀ U V, (∀ l ∈ s, U l = V l) → charged d r η α F P U = charged d r η α F P V := by
  intro U V h
  rw [charged,charged,f U V h,b U V h]

theorem charged_trial (d m : ℕ) (p : 0 < α) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (n : ℕ) [NeZero n], 2*m+1 < n → ∀ β : ℝ, 0 ≤ β →
    ∀ (r η : ℝ), 0 ≤ r → 0 < η → ∀ k : ℕ, max 1 (r/η) ≤ 2^k →
    ∀ (x : Site n) (F : Config n → ℂ), OnCurves d F → Supported (region x m) F →
    Visible (Real.sqrt (β+1)) r F → ∀ U,
    avg (fun z : Choices n (4^k) => Real.exp
      (charged d r η α F (penalty β (origin x m) (8*m))
        (randomize (Real.sqrt (β+1)) U U (enlarged x m) z))) ≤ C := by
  obtain ⟨C,c,a⟩ := row_penalty d (capacity m+capacity (8*m+1)) m p
  refine ⟨C,c,?_⟩
  intro n _ u β g r η y t k q x F e s w U
  let V := randomize (Real.sqrt (β+1)) U U (enlarged x m) (J:=4^k)
  let P := penalty β (origin x m) (8*m)
  obtain ⟨z,_,l⟩ := Finset.exists_min_image Finset.univ (fun i => P (V i)) Finset.univ_nonempty
  let H := P (V z)
  have j : 0 ≤ H := penalty_nonneg g _ _ _
  have y₀ := Real.one_le_sqrt.mpr (by linarith : 1 ≤ β+1)
  obtain ⟨A,v,h⟩ := visible_nearby x g (by linarith : 1 ≤ H+1) u w s (V z) (lt_add_one _)
  let B := 2+(8*m:ℕ)*(2*(H+1))+4
  have b : 1 ≤ B := by unfold B; linarith only [show 0 ≤ (8*m:ℕ)*(2*(H+1)) by positivity]
  have f := neighbour_add v (random_near (enlarged x m) y₀ U U z)
  rw [←add_div] at f
  have i := inverse_block e y₀ b y t rfl q A U (enlarged x m)
    (fun l h => reaches_near b y₀ (f l h))
  rw [inverse_at _ t h,mul_one] at i
  refine le_trans (avg_mono (g:=fun j => Real.exp (-(α*H)) *
    inverseTest d r η (F (randomize (Real.sqrt (β+1)) A U (enlarged x m) j))) ?_) ?_
  · intro i
    have w : F (V i) = F (randomize (Real.sqrt (β+1)) A U (enlarged x m) i) := by
      apply s
      intro l d
      have m₀ : l ∈ enlarged x m := Finset.mem_union_left _ d
      unfold V
      rw [randomize_on U _ _ _ _ m₀,randomize_on A _ _ _ _ m₀]
    change Real.exp (severity d * shortfall r η (F (V i)) - α * P (V i)) ≤ _
    dsimp only
    rw [inverseTest,←Real.exp_add,Real.exp_le_exp,←w]
    unfold H
    linarith only [mul_le_mul_of_nonneg_left (l i (Finset.mem_univ _)) p.le]
  rw [avg_constant]
  exact (mul_le_mul_of_nonneg_left (i.trans (pow_le_pow_right₀ (one_le_pow₀
    (row_one d b)) (enlarged_card x m))) (Real.exp_pos _).le).trans (a H j)

end ExactContacts.Fluctuation
