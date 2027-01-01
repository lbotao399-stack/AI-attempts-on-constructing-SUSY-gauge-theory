import ChargeSquare.Frame
import LatticeDag.Charges

/-! Iterated variations eventually leave the band of available weights. -/

noncomputable section

open scoped Topology SchwartzMap ComplexConjugate InnerProductSpace
open GoT GoT.Theory LatticeGap LatticeDag

namespace ChargeSquare

open GoT.WardLib LatticeDag.Charges
variable {T : Theory}

theorem spin_step (sp : ChargeSpinT T) (V : T.L) :
    T.rot spinPoint (T.δ 0 V) = scalar (-1) • T.δ 0 (T.rot spinPoint V) := by
  rw [spinPoint, sp.spin, Ring.inv_dg]
  simp [Fin.sum_univ_two, scalar]

theorem spin_pow (sp : ChargeSpinT T) (k : ℕ) (V : T.L) :
    T.rot spinPoint ((T.δ 0 ^ k) V) = scalar (-(k : ℤ)) • (T.δ 0 ^ k) (T.rot spinPoint V) := by
  induction k with
  | zero => simp [scalar]
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, spin_step sp, ih, map_smul, smul_smul,
      ← scalar_add, show -1 + -(k : ℤ) = -((k.succ : ℕ) : ℤ) by omega]
    rfl

theorem dim_pow (d : ∀ n, ∀ V ∈ T.dim n, T.δ 0 V ∈ T.dim (n + 1)) {n} {V : T.L}
    (h : V ∈ T.dim n) (k : ℕ) : (T.δ 0 ^ k) V ∈ T.dim (n + k) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact d _ _ ih

theorem no_overlap {k n : ℕ} (hk : 2 * n < k) {a : ℂ} (h : a ∈ band n) :
    scalar (-(k : ℤ)) * a ∉ band (n + k) := by
  obtain ⟨i,hi,rfl⟩ := h
  rintro ⟨j,hj,he⟩
  rw [← scalar_add] at he
  have e := injective_scalar he
  have := le_abs_self i
  have := neg_le_abs j
  omega

theorem long_power (r : LabelRotations T) (m : Matches T) (sp : ChargeSpinT T)
    (d : ∀ n, ∀ V ∈ T.dim n, T.δ 0 V ∈ T.dim (n + 1)) {n k : ℕ} {V : T.L}
    (h : V ∈ T.dim n) (hk : 2 * n < k) : (T.δ 0 ^ k) V = 0 := by
  have a := label_band r m h
  have b := label_band r m (dim_pow d h k)
  have s := shifted (T.δ 0 ^ k) (spin_pow sp k) (t := (band (n+k))ᶜ) (fun _ ha => no_overlap hk ha) a
  exact separate s b fun _ hx => hx

end ChargeSquare

#print axioms ChargeSquare.spin_step
#print axioms ChargeSquare.spin_pow
#print axioms ChargeSquare.dim_pow
#print axioms ChargeSquare.no_overlap
#print axioms ChargeSquare.long_power
