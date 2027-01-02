import WindowLog.Size
import WindowLog.Zeros
import WindowLog.Margin

/-! Equation (10.24) at the physical link and color indices. The same positive matrix, mean, and covariance supply every series and the exponent identity on the original rows. -/
namespace XuGap.WindowLog
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01
open ActualPhysicalWindowResidual851 Matrix Filter MeasureTheory Set
open PhysicalWindows (Coordinate roster radius decay)
open Sprint19 ActualSelectedGramWindowBinding851
open WindowJets (loss discrepancy)
open scoped Matrix.Norms.Operator

variable {l m : ℕ} [NeZero l] [NeZero m] {I R : Type} [Fintype R]
    (W : Windows I (Coordinate (l*m))) (Y : Rows (Coordinate (l*m)) R)
    {r ρ μ M : ℝ} (hr : 0 ≤ r)

def Expansion (W : Windows I (Coordinate (l*m))) (Y : Rows (Coordinate (l*m)) R)
    (ρ μ M : ℝ) {r : ℝ} (hr : 0 ≤ r) : Prop :=
  let A := fullSelectedGram W Y
  let j := fullSelectedSource W Y
  let O := roster l m r hr
  let C := actualSymCovariance A O
  let w := mean A O j
  let B := PhysicalWindows.absolute l ρ μ M
  let σ := decay ρ μ M M
  ∃ p : A.PosDef, C.PosDef ∧ Bound A O M B (loss σ (r/25) M B) ∧
    ‖A*C-1‖ ≤ M * discrepancy σ (r/25) M B ∧ M * discrepancy σ (r/25) M B ≤ 1/2 ∧
    (∀ x, 3*Real.log μ ≤ patchTrace p hr x ∧ patchTrace p hr x ≤ 3*Real.log M) ∧
    (∀ i, Summable (fun n => ∫ u in Ioi 0, ‖term A O i n u‖) ∧
      Summable (fun n => closedTerm A C i n)) ∧
    (Real.log A.det = (∑ x, patchTrace p hr x) -
      ∑ x, ∑' n, (-1:ℝ)^(n+1) * ∫ u in Ioi 0,
        blockTrace (actualRtilde A O u * actualDefect A O u ^ (n+1)) x) ∧
    (Real.log C.det = -Real.log A.det +
      ∑ x, ∑' n : ℕ, (-1:ℝ)^n / ((n:ℝ)+1) * blockTrace ((A*C-1)^(n+1)) x) ∧
    HasSum (fun n : ℕ => (-(A*C-1))^(n+1)*A) (C⁻¹-A) ∧
    (∀ z, HasSum (fun n : ℕ => z ⬝ᵥ (((-(A*C-1))^(n+1)*A) *ᵥ z) / 2)
      (z ⬝ᵥ ((C⁻¹-A) *ᵥ z) / 2)) ∧
    (∀ g, 0 < g → ∀ z,
      -(energy W Y (w + g • z) - energy W Y w) / g^2 + z ⬝ᵥ (C⁻¹ *ᵥ z) / 2 =
        linear g A w j ⬝ᵥ z +
          ∑' n : ℕ, z ⬝ᵥ (((-(A*C-1))^(n+1)*A) *ᵥ z) / 2) ∧
    ∀ i, i ∉ W.active → Inactive A j O p i

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {t D : ℝ} {U : E → Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ}
    {L : Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ}

theorem expansion
    (h : WindowJets.Family 0 x t D (PhysicalWindows.distance l m (AxialCopies.center l))
      ρ μ M M U L) (e : U x = fullSelectedGram W Y) (w : radius l ρ μ M ≤ r) :
    Expansion W Y ρ μ M hr := by
  have z := PhysicalWindows.locality l m (AxialCopies.center l)
    h.spec.positive h.spec.gap h.spec.high h.spec.size (PhysicalWindows.threshold_le w)
  have k := margins h z (PhysicalWindows.margin h.spec w) (div_nonneg hr (by norm_num))
  have p := h.positive x
  have low := h.lower
  have high := h.upper
  rw [e] at k p low high
  obtain ⟨b,c,u,v⟩ := k
  have s := (u.trans v).trans_lt (show (1:ℝ)/2 < 1 by norm_num)
  exact ⟨p,c,b,u,v,trace_bounds p low high h.spec.gap hr,
    fun i => ⟨absolute p b i,closed_absolute s i⟩,physical_det p hr b,blocks_covariance p c s,
    inverse_correction s,quadratic_sum s,fun _ hg z => row_ratio W Y s hg _ z,
    fun _ hi => inactive_rows W Y _ p hi⟩

end
end XuGap.WindowLog
#print axioms XuGap.WindowLog.Expansion
#print axioms XuGap.WindowLog.expansion
