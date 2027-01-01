import SeaRoster.Independent

/-! Two disjoint sets of coordinates suffice regardless of spectral multiplicities. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRoster

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
open SeaTranslations
open SeaFilter
open SeaWidths SeaGeometry
open SeaZero
open SeaRatio
open SeaMoment
open SeaLocal
open SeaIsotropy
open SeaChiral
open SeaMeasured
open SeaFour
open OriginalMeasure.Occupied (fieldKet field_read blade)
variable {α γ : Type*} {k d : ℕ}
variable (flag : γ → Bool)
variable [Fintype γ] {T H : ℝ}
variable (Q : γ → γ → ℝ) (F : (Fin (2*d) → γ) → ℝ)
variable (qt : 0 ≤ T) (qh : 0 ≤ H)
variable (q : ∀ u v, 0 ≤ Q u v) (w : ∀ p, 0 ≤ F p)
variable (all : ∑ u, ∑ v, Q u v ≤ T)
variable (hot : ∑ u, ∑ v, marked flag u v (Q u v) ≤ H)
variable (ih : ∀ s : ℕ, ∑ p, gate flag s p (F p) ≤ allowance T H d s)

include q w qt qh all hot ih in
theorem edge_bound (s : ℕ) :
    ∑ u, ∑ v, ∑ p, together flag s Q F u v p ≤ portion T H d s := by
  cases s with
  | zero =>
    have r := ih 0
    simp only [gate_zero] at r
    simp only [together,passes,Nat.mul_zero,Nat.zero_le,if_true,portion]
    exact separate Q F qt all w r
  | succ s =>
    have h := separate Q (fun p => gate flag (s+1) p (F p)) qt all
      (fun _ => gate_nn flag _ _ (w _)) (ih (s+1))
    have k := separate (fun u v => marked flag u v (Q u v)) (fun p => gate flag s p (F p))
      qh hot (fun _ => gate_nn flag _ _ (w _)) (ih s)
    apply le_trans _ (add_le_add h k)
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ =>
      Finset.sum_le_sum fun p _ => choose_now flag s _ u v (q u v) (w p)

#print axioms XuGap.SeaRoster.edge_bound

end XuGap.SeaRoster
