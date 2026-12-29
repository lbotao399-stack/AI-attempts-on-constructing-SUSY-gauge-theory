import XuGap.ActualStationaryCurvedPathBound948

/-! Actual marked rooted classical transport roster, all individual
ordered path terms maintained. Bounds use actual path lengths. -/
noncomputable section
namespace XuGap.ActualStationaryMarkedHistory948
open scoped Matrix Matrix.L2OpNorm
open XuGap.NativePTransitions947 XuGap.ActualMagneticSignedPaths XuGap.ActualMagneticPathTransport
open XuGap.ActualStationaryPathForceJets948 XuGap.ActualStationaryCurvedPath948
open XuGap.ActualStationaryCurvedPathBound948

structure Datum where
  root:Site
  path:List Step
  coefficient:ℝ

def jet (U V:LinkBase) (A:LinkLog) (k:Fin 3) (d:Datum):Mat :=
  d.coefficient • (if k=0 then pathJ0 U V A d.root d.path 0 else
    if k=1 then pathJ1 U V A d.root d.path 0 else pathJ2 U V A d.root d.path 0)

theorem jet_le (U V:LinkBase) (A:LinkLog) (M:ℝ) (hM:0≤M)
    (hu:∀ x i,‖U x i‖≤1) (hv:∀ x i,‖V x i‖≤1) (ha:∀ x i,‖A x i‖≤M)
    (k:Fin 3) (d:Datum) :
    ‖jet U V A k d‖≤abs d.coefficient*((1+(d.path.length:ℝ))*(1+M))^2 := by
  obtain ⟨b0,b1,b2⟩:=curved_bounds U V A M hM hu hv ha d.root d.path
  have h : 0≤(d.path.length:ℝ):=by positivity
  have hL : (d.path.length:ℝ)*M≤(1+(d.path.length:ℝ))*(1+M) := by nlinarith
  have hU : 1≤(1+(d.path.length:ℝ))*(1+M) := by nlinarith
  unfold jet
  rw [norm_smul,Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  fin_cases k
  · simp only [Fin.zero_eta,if_true]
    exact b0.trans (by nlinarith)
  · simp only [Fin.isValue,show (1:Fin 3)≠0 by decide,if_false,if_true]
    exact b1.trans (by nlinarith)
  · simp only [Fin.isValue,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide,if_false]
    exact b2.trans (by nlinarith [pow_le_pow_left₀ (show 0≤(d.path.length:ℝ)*M by positivity) hL 2])

theorem actual_series_norm (D:ℕ→Datum) (U V:LinkBase) (A:LinkLog)
    (M:ℝ) (hM:0≤M) (hu:∀ x i,‖U x i‖≤1) (hv:∀ x i,‖V x i‖≤1)
    (ha:∀ x i,‖A x i‖≤M)
    (h : Summable (fun n=>abs (D n).coefficient *(1+((D n).path.length:ℝ))^2))
    (k:Fin 3) :
    Summable (fun n=>‖jet U V A k (D n)‖) := by
  apply Summable.of_nonneg_of_le (fun _=>norm_nonneg _) _ (h.mul_right ((1+M)^2))
  intro n
  have b:=jet_le U V A M hM hu hv ha k (D n)
  convert b using 1
  ring

end XuGap.ActualStationaryMarkedHistory948
end
#print axioms XuGap.ActualStationaryMarkedHistory948.jet_le
#print axioms XuGap.ActualStationaryMarkedHistory948.actual_series_norm
