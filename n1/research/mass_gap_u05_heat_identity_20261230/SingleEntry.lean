import ThermalWords.FinalPair

/-! Move an arbitrary last row to one available coordinate. The phase and transformed coordinate work for every skew matrix simultaneously. -/
noncomputable section
namespace ThermalWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {N k : ℕ} {M D T X : Kernel N} {w : Fin k → Fin N}
variable {i j b : Fin N} {a z : ℂ}

theorem rotate_skew (s : Skew M) (T : Kernel N) : Skew (Tᵀ*M*T) := by
  have q : Mᵀ = -M := Matrix.ext fun i j => s i j
  have e : (Tᵀ*M*T)ᵀ = -(Tᵀ*M*T) := by
    rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,q,
      neg_mul,mul_neg,mul_assoc]
  exact Matrix.ext_iff.mpr e

variable [NeZero N]

theorem reduce_row (X : Kernel N) (w : Fin k → Fin N) (b : Fin N) :
    ∃ (T : Kernel N) (c : ℂ) (v : Fin (k+2) → Fin N), star T * T = 1 ∧ ‖c‖ ≤ ‖X‖ ∧
      ∀ M : Kernel N, T.det * endRow M X w b = c * value (Tᵀ*M*T) v := by
  obtain ⟨T,p,t,h,a⟩ := concentrate X w b
  refine ⟨T,(X*T) b p,Fin.addCases w ![b,p],t,(entry_le _ _ _).trans (unit_mul_bound t X),?_⟩
  intro M
  rw [← endRow_rotate M X h,endRow_single _ a]

theorem row_bound (s : Skew M) (h : ‖M‖ ≤ 1) (X : Kernel N) (w : Fin k → Fin N)
    (b : Fin N) (ih : ∀ (A : Kernel N), Skew A → ‖A‖ ≤ 1 →
      ∀ v : Fin (k+2) → Fin N, ‖value A v‖ ≤ 1) :
    ‖endRow M X w b‖ ≤ ‖X‖ := by
  obtain ⟨T,c,v,t,hc,a⟩ := reduce_row X w b
  have e := congrArg (fun x : ℂ => ‖x‖) (a M)
  simp only [norm_mul,unit_det_norm t,one_mul] at e
  rw [e]
  exact (mul_le_of_le_one_right (norm_nonneg _)
    (ih _ (rotate_skew s T) ((rotated_bound t M).trans h) v)).trans hc

#print axioms ThermalWords.rotate_skew
#print axioms ThermalWords.reduce_row
#print axioms ThermalWords.row_bound

end ThermalWords
end
