import ChargedWave.Observation

/-! A menu consists of observations on common finite lattices. Only the first offset needs a ceiling on its even weight. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open LatticeDag LatticeDag.Flow
open scoped SchwartzMap
open GoT GoT.Theory LatticeGap LatticeDag.BoundsSplit LatticeDag.NameList
open LatticeDag.FieldNodes LatticeDag.Decay LatticeDag.Charges
open SparseRunning
namespace ChargedWave

variable {tr : Trajectory}

def Good (R : Renormalization tr) (n : Names) (f g : Test) (h b c B K : ℝ) (k : ℕ)
    (D : ℝ) (m i N : ℕ) : Prop :=
  ∀ j : Fin 21, ∃ u t : ℝ, Row R n f g h (m+j.val) i N u t b c B ∧
    D ≤ u ∧ D ≤ t ∧ (j.val = 0 → u ≤ K * ((m:ℝ)+1)^k)

def Menu (R : Renormalization tr) (n : Names) (f g : Test) (h : ℝ) (p e : ℕ → ℕ) : Prop :=
  ∃ b c B K : ℝ, 0 < c ∧ ∃ k : ℕ,
    ∀ D : ℝ, 0 < D → ∀ A : ℕ, ∃ m ≥ A, ∃ᶠ i in atTop, ∃ᶠ N in atTop,
      Good R n f g h b c B K k D m (p i) (e N)

theorem beat {ρ c : ℝ} (p : 0 < ρ) (q : ρ < 1) (C K : ℝ) (k : ℕ) (r : 0 < c) :
    ∀ᶠ m : ℕ in atTop, 4 * (C * ρ^m) * (K * ((m:ℝ)+1)^k)^2 < c := by
  have t : Tendsto (fun m : ℕ => (m:ℝ)^(k*2) * ρ^m) atTop (𝓝 0) :=
    tendsto_pow_const_mul_const_pow_of_abs_lt_one (k*2) (by rwa [abs_of_pos p])
  have l := (t.comp (tendsto_add_atTop_nat 1)).const_mul (4 * C * K^2 / ρ)
  rw [mul_zero] at l
  filter_upwards [l.eventually (gt_mem_nhds r)] with m hm
  convert hm using 1
  simp only [comp_apply, Nat.cast_add, Nat.cast_one, pow_mul, pow_succ]
  field_simp
  ring

end ChargedWave

#print axioms ChargedWave.beat
