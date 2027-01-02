import ExactContacts.ActionRange

/-!
# Two-sided interacting plaquette law with no assumption on the renormalization group
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open LatticeGap LatticeGap.Xi ExactContacts.Marked ExactContacts.Radial
namespace ExactContacts.Curvature

variable {n : ℕ} [NeZero n] {β t c C : ℝ}

theorem positive (b : Geometry) (P : Bool) (p : 0 ≤ β) : 0 < mass P b.n β := by
  cases P
  · obtain ⟨c,h,u⟩ := ap_floor
    have y := u b β (Real.sqrt (β+1)) p (Real.one_le_sqrt.mpr (by linarith))
      (by rw [Real.sq_sqrt (by positivity)]; linarith)
    exact lt_of_lt_of_le (by positivity) y
  exact MagneticVacuum.vacuum_pos b β

theorem physical_range :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N, ∀ b : Geometry, N ≤ b.n →
    ∀ β : ℝ, 1 ≤ β → β ≤ (b.n:ℝ)^2 → ∀ P : Bool,
      c*(b.n:ℝ)^4 ≤ β*mean P b.n β ∧ β*mean P b.n β ≤ C*(b.n:ℝ)^4 := by
  obtain ⟨L,l,N,t⟩ := vacuum_tails (q:=1/2) (by norm_num)
  obtain ⟨K,u,M,g⟩ := vacuum_moment
  refine ⟨1/(4*L^2),2*K,by positivity,by positivity,max M N,?_⟩
  intro b j β w k P
  have p := zero_le_one.trans w
  have pr := positive b P p
  have n : 0 < b.n := NeZero.pos _
  have z := weight_continuous b P β
  have v := t b (by omega) β w k P
  rw [←weight_mass b] at v
  have a := perSite_lower P p l z (weight_nonneg _ _) v
  have e := every_order P p z (weight_nonneg _ _) (g b (by omega) β p k P) 1
  simp only [pow_one,Nat.factorial_one,Nat.cast_one,one_mul] at e
  rw [perSite_mean b,weight_mass b] at a
  rw [perSite_mean b] at e
  unfold mean
  constructor
  · rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)] at a
    rw [mul_div_assoc',div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) pr]
    linarith only [a]
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at e
  rw [mul_div_assoc',div_le_iff₀ pr]
  linarith only [e]

end ExactContacts.Curvature
