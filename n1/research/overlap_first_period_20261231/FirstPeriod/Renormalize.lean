import FirstPeriod.Six

/-! Adding a real constant to both holomorphic scalar subtractions on each lattice. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open LatticeGap LatticeDag LatticeDag.Energy
open SlopeSelection Recon Recon.OnePt

namespace FirstPeriod

variable {fam : CouplingFamily} {S : Disk fam} {j l K : ℕ} {C₁ : ℝ}

def changeDisk (S : Disk fam) (D : ℕ → ℕ → ℝ) : Disk fam where
  R := S.R
  pos := S.pos
  lo := S.lo
  hi := S.hi
  w x i N := S.w x i N + D i N
  F i N z := (Real.exp (-D i N) : ℂ) * S.F i N z
  FP i N z := (Real.exp (-D i N) : ℂ) * S.FP i N z
  b := S.b
  F_eq i N x hx := by
    rw [S.F_eq _ _ x hx, neg_add, Real.exp_add]
    push_cast
    ring
  FP_eq i N x hx := by
    rw [S.FP_eq _ _ x hx, neg_add, Real.exp_add]
    push_cast
    ring
  b_eq := S.b_eq

theorem change_formulas {W : ℕ → ℕ → ℂ → ℂ} (form : Energy.Formulas S W)
    (D : ℕ → ℕ → ℝ) : Energy.Formulas (changeDisk S D)
      (fun i N z => W i N z + (D i N : ℂ)) where
  W_eq i N x hx := by simp only [form.W_eq _ _ x hx, changeDisk, Complex.ofReal_add]
  W_hol i N := (form.W_hol i N).add (differentiableOn_const _)
  F_def i N z := by
    simp only [changeDisk, form.F_def, neg_add, Complex.exp_add, Complex.ofReal_exp,
      Complex.ofReal_neg]
    ring
  FP_def i N z := by
    simp only [changeDisk, form.FP_def, neg_add, Complex.exp_add, Complex.ofReal_exp,
      Complex.ofReal_neg]
    ring

theorem change_bound {D : ℕ → ℕ → ℝ} (h : ∀ i N, 0 ≤ D i N)
    (b : Energy.PartitionBound S) : Energy.PartitionBound (changeDisk S D) := by
  obtain ⟨M, hb⟩ := b
  refine ⟨M, fun i N z hz => ?_⟩
  have aux (v : ℂ) : ‖(Real.exp (-D i N) : ℂ) * v‖ ≤ ‖v‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (h i N)))
  exact ⟨(aux _).trans (hb i N z hz).1, (aux _).trans (hb i N z hz).2⟩

theorem change_twist {D : ℕ → ℕ → ℝ} (h : ∀ i N, 0 ≤ D i N)
    (b : Energy.TwistBound S) : Energy.TwistBound (changeDisk S D) := by
  intro i δ hδ ε hε
  filter_upwards [b i δ hδ ε hε] with N hn
  have h1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (h i N))
  simp only [changeDisk, neg_add, Real.exp_add]
  nlinarith only [mul_le_mul_of_nonneg_right hn (Real.exp_pos (-D i N)).le,
    mul_le_of_le_one_left hε.le h1]

end FirstPeriod

#print axioms FirstPeriod.change_formulas
#print axioms FirstPeriod.change_bound
#print axioms FirstPeriod.change_twist
