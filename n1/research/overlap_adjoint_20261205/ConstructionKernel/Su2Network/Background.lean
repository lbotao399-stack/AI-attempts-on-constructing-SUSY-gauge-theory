import Su2Network.Series

/-! A tilt of twice the series rate pays for every unmarked endpoint. The extra half-rate makes the coordinate sum finite uniformly in the box. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Network
open XuGap.Su2Construction.Scalar
open XuGap.Su2Construction.Fine
open XuGap.Su2Construction.Weighted
open XuGap.Su2Construction.Block
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualU1WilsonFrameU01 ActualU1AdmittedPolarityU01
open ActualU1BlockShiftU01 ActualU1PolaritySpectralU01
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

abbrev point (i : Slot n) := i.1
abbrev root (i : Slot n) := cells n (i.1,0)
abbrev FineRows (d : Window) (F : Chart n → Op n) (b : ℝ) := Rows d point point F b

theorem cost_pos {t : ℝ} (ht : 0 < t) : 0 < slotCost t := by
  have := fee_pos ht
  unfold slotCost siteCost
  positivity

variable [NeZero n] {d : Window} {A : Op n} {b : ℝ}

theorem from_tilts (h : ∀ f, Slope (2*d.rate) f →
    ‖weight (slots f) (slots f) A‖ ≤ b) :
    FineRows d (fun _ => A) (b * slotCost d.rate) := by
  refine ⟨fun i j => ‖A i j‖ * Real.exp (d.rate * length i.1 j.1),fun i j =>
    constant d i.1 j.1 (A i j),?_⟩
  intro i
  have ht := d.rate_pos
  let f := fun y => -(2*d.rate) * (length i.1 y : ℝ)
  have hf := h f (incline i.1 (by positivity))
  have hb := (norm_nonneg _).trans hf
  apply le_trans _ (mul_le_mul_of_nonneg_left (slots_sum i.1 ht) hb)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have he := (entry_bound _ i j).trans hf
  rw [Weighted.entry,norm_mul,Complex.norm_of_nonneg (Real.exp_pos _).le] at he
  refine le_trans ?_ (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le)
  apply le_of_eq
  rw [mul_comm (Real.exp _) ‖A i j‖,mul_assoc,← Real.exp_add]
  simp only [slots,f,length_self,Nat.cast_zero,mul_zero,zero_sub,neg_mul,neg_neg]
  congr 2
  ring

variable {β m M : ℝ}

theorem base_inverse {U : Config (n*3)} (h : U ∈ closure {V | gaugeDensity β V ≠ 0})
    (hm : 0 ≤ m) (hM : m ≤ M) (hd : 2*d.rate ≤ width M) :
    FineRows d (fun _ => (lifted U m)⁻¹) (20000 * slotCost d.rate) :=
  from_tilts (fun _ hf => inverse_left h hm hM (by linarith [d.rate_pos]) hd hf _ (by simp))

variable {U : Config n}

theorem tilted_H (h : U ∈ closure {V | gaugeDensity β V ≠ 0})
    (hd : 2*d.rate ≤ 1/16384) {f : Site n → ℝ} (hf : Slope (2*d.rate) f) :
    ‖weight (slots f) (slots f) (wilsonH U)‖ ≤ 9 ∧
    ‖weight (slots f) (slots f) (slack (wilsonH U))‖ ≤ 1023/1024 := by
  have hn : ‖wilsonH U‖ ≤ 8 := by nlinarith [bg_norm β U (as_background h)]
  have hp := wilson_change U (by linarith [d.rate_pos]) (by linarith) hf
  constructor
  · linarith [add_norm (weight (slots f) (slots f) (wilsonH U)) (wilsonH U)]
  rw [slack,map_sub,identity,map_smul,power]
  exact perturbed_slack _ _ hn (sharp_slack h) (by linarith)

theorem base_H (h : U ∈ closure {V | gaugeDensity β V ≠ 0}) (hd : 2*d.rate ≤ 1/16384) :
    FineRows d (fun _ => wilsonH U) (9 * slotCost d.rate) :=
  from_tilts (fun _ hf => (tilted_H h hd hf).1)

theorem base_slack (h : U ∈ closure {V | gaugeDensity β V ≠ 0})
    (hd : 2*d.rate ≤ 1/16384) (k : ℕ) :
    FineRows d (fun _ => (slack (wilsonH U))^k) (slotCost d.rate * (1023/1024)^k) := by
  rw [mul_comm]
  apply from_tilts
  intro f hf
  rw [power]
  exact geom _ (tilted_H h hd hf).2 k

theorem base_spin (d : Window) (P : Matrix (Fin 4) (Fin 4) ℂ)
    (hp : ‖liftSpin (n:=n) P‖ ≤ 1) :
    FineRows d (fun _ => liftSpin (n:=n) P) (slotCost d.rate) := by
  rw [← one_mul (slotCost _)]
  apply from_tilts
  intro f _
  rw [spin]
  exact hp

end XuGap.Su2Construction.Network
end
