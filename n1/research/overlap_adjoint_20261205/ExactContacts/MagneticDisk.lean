import ExactContacts.MagneticRatio

/-!
# A deterministic disk at the prescribed coupling, uniform in period and choice of profiles
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open LatticeGap LatticeGap.Xi ExactContacts.Marked ExactContacts.Radial
namespace ExactContacts.Curvature

variable {n : ℕ} [NeZero n] {β t c C : ℝ}

attribute [local instance] linkProb
namespace TiltLaw

variable {P : Bool} (l : TiltLaw n P) {x y h : ℝ}

open scoped ComplexOrder
variable {Q : Programme} {X : Auxiliary Q} {f g : GoT.Test} {i N : ℕ}

theorem magnetic_disk {ε : ℝ} (p : 0 < ε) (u : ε ≤ 1/2) :
    ∃ c : ℝ, 0 < c ∧ ∀ {Q : Programme} {X : Auxiliary Q} {f g : GoT.Test},
    Marked.Profiles X.d f g → f ≠ 0 → g ≠ 0 → ∀ i, 2*X.d ≤ Q.tr.side i →
    ∀ᶠ N in atTop, 0 < Q.tr.β i N ∧ 0 < (X.pair i N f g).re ∧
    ∀ z : ℂ, ‖z‖ * (X.size N:ℝ)^4 ≤ c*Q.tr.β i N →
      magneticNumerator X N f g (Q.tr.β i N+z) ≠ 0 ∧
      partition true (X.size N) (Q.tr.β i N+z) ≠ 0 ∧
      ‖magneticPair X i N f g (Q.tr.β i N+z) / X.pair i N f g - 1‖ ≤ 4*ε := by
  obtain ⟨C,m,s⟩ := common_cost
  have y := Real.log_pos m
  let c := min (1/2) (Real.log (1+ε)/(2*Real.log C))
  have j : 0 < c := lt_min (by norm_num) (div_pos (Real.log_pos (by linarith)) (by positivity))
  refine ⟨c,j,?_⟩
  intro Q X f g v z w i d
  filter_upwards [s v z w i d] with N h
  refine ⟨h.1,?_,?_⟩
  · rw [realPair_eq v h.2.1 d,Complex.ofReal_re]
    exact realPair_positive _ h.1.le
  intro a b
  have k : ‖a‖ ≤ Q.tr.β i N/2 := calc
    _ ≤ ‖a‖ * (X.size N:ℝ)^4 := le_mul_of_one_le_right (norm_nonneg _)
      (one_le_pow₀ (by exact_mod_cast NeZero.one_le))
    _ ≤ c*Q.tr.β i N := b
    _ ≤ _ := (mul_le_mul_of_nonneg_right (min_le_left _ _) h.1.le).trans_eq (by ring)
  refine physical_ratio v d h.1 h.2.1 (zero_lt_one.trans m) h.2.2.1 h.2.2.2 k p.le u ?_
  have l := (le_div_iff₀' (show 0 < 2*Real.log C by positivity)).mp
    (show c ≤ Real.log (1+ε)/(2*Real.log C) from min_le_right _ _)
  exact (mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ 2*Real.log C)).trans
    (by rw [←mul_assoc,mul_comm (Q.tr.β _ _)];exact mul_le_mul_of_nonneg_right l h.1.le)

end TiltLaw

end ExactContacts.Curvature
