import ThermalWords.MinorBound

/-! A simultaneous rotation for both skew contractions avoids any sum of absolute errors over the available slots. -/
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
variable [NeZero N]

theorem row_difference (s : Skew M) (h : ‖M‖ ≤ 1) (t : Skew D) (g : ‖D‖ ≤ 1)
    (w : Fin k → Fin N) (b : Fin N) (q : ℕ)
    (ih : ∀ A : Kernel N, Skew A → ‖A‖ ≤ 1 → ∀ B : Kernel N, Skew B → ‖B‖ ≤ 1 →
      ∀ v : Fin (k+2) → Fin N, ‖value A v - value B v‖ ≤ q * ‖A-B‖) :
    ‖endRow M M w b - endRow D M w b‖ ≤ q * ‖M-D‖ := by
  obtain ⟨T,c,v,u,hc,a⟩ := reduce_row M w b
  have ds : ‖Tᵀ*M*T - Tᵀ*D*T‖ ≤ ‖M-D‖ := by
    simpa only [mul_sub,sub_mul] using rotated_bound u (M-D)
  have e : T.det * (endRow M M w b - endRow D M w b) =
      c * (value (Tᵀ*M*T) v - value (Tᵀ*D*T) v) := by rw [mul_sub,a,a,mul_sub]
  have en := congrArg (fun x : ℂ => ‖x‖) e
  simp only [norm_mul,unit_det_norm u,one_mul] at en
  rw [en]
  apply (mul_le_of_le_one_left (norm_nonneg _) (hc.trans h)).trans
  exact (ih _ (rotate_skew s T) ((rotated_bound u M).trans h)
    _ (rotate_skew t T) ((rotated_bound u D).trans g) v).trans
      (mul_le_mul_of_nonneg_left ds (by positivity))

theorem row_replace (s : Skew D) (h : ‖D‖ ≤ 1) (M : Kernel N) (w : Fin k → Fin N)
    (b : Fin N) : ‖endRow D M w b - endRow D D w b‖ ≤ ‖M-D‖ := by
  rw [← endRow_sub]
  exact row_bound s h _ _ _ (fun _ a g v => minor_bound a g v)

#print axioms ThermalWords.row_difference
#print axioms ThermalWords.row_replace

end ThermalWords
end
