import SeaZero.Polynomial

/-! Each undivided ordered Berezin coefficient uses at most one mass per paired pair of slots. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaZero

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
theorem ordered_deg {N k : ℕ} (A : ℝ → Matrix (Fin N) (Fin N) ℂ)
    (f : Fin k → Fin N → ℂ) (h : ∀ i j, DegreeBound 1 (fun m => A m i j)) :
    DegreeBound ((N-k)/2) (fun m => orderedWord N k (A m) f) := by
  unfold orderedWord
  by_cases hN : N=0
  · simp only [dif_pos hN]
    exact constant_deg _ _
  simp only [dif_neg hN]
  by_cases hk : k ≤ N ∧ (N-k)%2=0
  · simp only [if_pos hk, div_eq_inv_mul]
    apply multiple_deg
    apply sum_deg
    intro π
    apply multiple_deg
    simpa only [Fintype.card_fin] using product_deg
      (ι := Fin ((N-k)/2)) (fun j =>
        h (π ⟨(k+2*j.val)%N, Nat.mod_lt _ (Nat.pos_of_ne_zero hN)⟩)
          (π ⟨(k+2*j.val+1)%N, Nat.mod_lt _ (Nat.pos_of_ne_zero hN)⟩))
  · simp only [if_neg hk]
    exact constant_deg _ _

variable {n : ℕ} [NeZero n]

theorem majorana_deg (U : Config n) (i j : Slot n) :
    DegreeBound 1 (fun m => majoranaMatrix U m i j) := by
  simp only [majoranaMatrix,massive,Matrix.mul_apply,Matrix.add_apply,Matrix.smul_apply,
    smul_eq_mul]
  apply sum_deg
  intro k
  exact multiple_deg _ (linear_deg _ _)

theorem word_deg (U : Config n) (k : ℕ) (f : Fin k → Row n) :
    DegreeBound ((slotCount n-k)/2) (fun m => fieldWord U m k f) :=
  ordered_deg (fun m => orderedMatrix (majoranaMatrix U m)) _
    (fun _ _ => majorana_deg U _ _)

theorem slice_deg (U : Config n) (f w : Row n) (c : ℝ) :
    DegreeBound ((slotCount n-2)/2) (fun m => sliced U m f w c) :=
  word_deg U 2 (fields U (f ᵥ* heightProjection U c) w)

theorem vacuum_deg (U : Config n) :
    DegreeBound (slotCount n/2) (fun m => vacuum U m) := by
  have b := word_deg U 0 (fun j => Fin.elim0 j)
  simpa only [fieldWord_empty, Nat.sub_zero] using b

#print axioms XuGap.SeaZero.ordered_deg
#print axioms XuGap.SeaZero.majorana_deg
#print axioms XuGap.SeaZero.word_deg
#print axioms XuGap.SeaZero.slice_deg
#print axioms XuGap.SeaZero.vacuum_deg

end XuGap.SeaZero
