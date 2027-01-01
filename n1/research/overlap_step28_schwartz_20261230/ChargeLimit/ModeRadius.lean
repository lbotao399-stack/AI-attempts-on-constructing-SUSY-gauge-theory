import Paper.ZeroMode

/-! Sharp flat gap with a fourth-order departure of the spectral radius from one. -/
noncomputable section
open Paper Matrix Filter
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Dispersion

abbrev Spin := Matrix (Fin 4) (Fin 4) ℂ
abbrev Phase := Fin 4 → ℂ
abbrev Momentum := Fin 4 → ℝ
variable {N : ℕ+} {cut : Lattice N} {z : Phase} {u : Component N → ℂ} {i : Fin 4}

def Unitary (z : Phase) := ∀ i, star (z i) * z i = 1
def decrement (z : Phase) (i : Fin 4) := 1 - (z i).re
def defect (z : Phase) := ∑ i, decrement z i
def mass (z : Phase) := -1 + defect z
def sine (z : Phase) (i : Fin 4) := (z i).im
def energy (z : Phase) := mass z ^ 2 + ∑ i, (sine z i) ^ 2
def radius (z : Phase) := Real.sqrt (energy z)

lemma Unitary.circle (h : Unitary z) (i : Fin 4) :
    (z i).re ^ 2 + (z i).im ^ 2 = 1 := by
  have he := congrArg Complex.re (h i)
  simp only [Complex.mul_re,Complex.star_def,Complex.conj_re,Complex.conj_im,
    Complex.one_re] at he
  nlinarith

lemma Unitary.decrement_nonneg (h : Unitary z) (i : Fin 4) :
    0 ≤ decrement z i := by
  unfold decrement
  nlinarith [h.circle i,sq_nonneg ((z i).im)]

lemma Unitary.nonneg (h : Unitary z) : 0 ≤ defect z :=
  Finset.sum_nonneg fun i _ => h.decrement_nonneg i

theorem Unitary.energy_eq (h : Unitary z) :
    energy z = 1 + defect z ^ 2 - ∑ i, decrement z i ^ 2 := by
  have he (i : Fin 4) : sine z i ^ 2 = 2 * decrement z i - decrement z i ^ 2 := by
    unfold sine decrement
    nlinarith [h.circle i]
  simp only [energy,he,Finset.sum_sub_distrib,← Finset.mul_sum,mass,defect]
  ring

lemma Unitary.gap (h : Unitary z) : 1 ≤ energy z := by
  have he : ∑ i, decrement z i ^ 2 ≤ defect z ^ 2 := by
    rw [sq (defect z)]
    conv_rhs => arg 1; unfold defect
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi => by
      rw [sq]
      exact mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun j _ => h.decrement_nonneg j) hi) (h.decrement_nonneg i)
  linarith [h.energy_eq]

lemma Unitary.radius_sq (h : Unitary z) : radius z ^ 2 = energy z :=
  Real.sq_sqrt (zero_le_one.trans h.gap)

lemma Unitary.one_le (h : Unitary z) : 1 ≤ radius z :=
  Real.one_le_sqrt.mpr h.gap

lemma Unitary.pos (h : Unitary z) : 0 < radius z :=
  zero_lt_one.trans_le h.one_le

theorem Unitary.quartic (h : Unitary z) :
    radius z - 1 ≤ defect z ^ 2 / 2 := by
  have hn : 0 ≤ ∑ i, decrement z i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  nlinarith [h.radius_sq,h.energy_eq,sq_nonneg (radius z - 1)]

end ChargeLimit.Dispersion
