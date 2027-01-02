import Su2Network.Entry

/-! Products concatenate occurrences in their original order. Moving a physical endpoint costs the exponential of the added displacement. -/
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

variable {d : Window} {x y z : Site n} {b c : ℝ} {F G : Chart n → ℂ}

theorem Expands.sub (h : Expands d x y F b) (k : Expands d x y G c) :
    Expands d x y (fun u => F u - G u) (b+c) := by
  simpa [sub_eq_add_neg] using h.add (k.scale (-1))

theorem Expands.bound (h : Expands d x y F b) {u : Chart n} (hu : Inside d.radius u) :
    ‖F u‖ ≤ b := by
  obtain ⟨I,w,a,hs,h,he⟩ := h
  exact ((he u hu).norm_le_of_bounded hs.hasSum (fun _ => price_eval _ _ _ _ _ hu)).trans h

theorem Expands.mul [NeZero n] (h : Expands d x y F b) (k : Expands d y z G c) :
    Expands d x z (fun u => F u * G u) (b*c) := by
  have hb := h.nonneg
  obtain ⟨I,w,a,hs,h,he⟩ := h
  obtain ⟨J,v,f,ht,k,hf⟩ := k
  let p := fun i => price d x y (w i) (a i)
  let q := fun j => price d y z (v j) (f j)
  have hp : 0 ≤ p := fun _ => price_nonneg _ _ _ _ _
  have hq : 0 ≤ q := fun _ => price_nonneg _ _ _ _ _
  have hu := hs.mul_of_nonneg ht hp hq
  have hd (i : I × J) := price_mul d x y z (w i.1) (v i.2) (a i.1) (f i.2)
  have hl := Summable.of_nonneg_of_le (fun _ => price_nonneg _ _ _ _ _) hd hu
  refine ⟨I × J,fun i => w i.1 ++ v i.2, fun i => a i.1 * f i.2,hl,?_,?_⟩
  · have hh := (hs.hasSum.mul ht.hasSum hu).tsum_eq
    exact (hl.tsum_le_tsum hd hu).trans (hh.le.trans
      (mul_le_mul h k (tsum_nonneg fun j => hq j) hb))
  intro u h₀
  have h₁ := he u h₀
  have h₂ := hf u h₀
  have hh := h₁.mul h₂ (summable_mul_of_summable_norm
    (f:=fun i => a i * monomial (w i) u) (g:=fun j => f j * monomial (v j) u)
    h₁.summable.norm h₂.summable.norm)
  apply hh.congr_fun
  intro i
  rw [monomial_append]
  ring

theorem Expands.shift (h : Expands d x y F b) (x' y' : Site n)
    [NeZero n] : Expands d x' y' F
      (Real.exp (d.rate * (length x' x + (length y y':ℝ))) * b) := by
  obtain ⟨I,w,a,hs,h,he⟩ := h
  let m := Real.exp (d.rate * (length x' x + (length y y':ℝ)))
  have hi (i : I) : price d x' y' (w i) (a i) ≤ m * price d x y (w i) (a i) := by
    have hl : walk x' (w i) y' ≤ length x' x + length y y' + walk x (w i) y := by
      have h₁ := walk_left x' x y' (w i)
      have h₂ := join x y y' (w i) []
      rw [List.append_nil,walk] at h₂
      omega
    have hu := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (Nat.cast_le (α:=ℝ) |>.mpr hl) d.rate_pos.le)
    rw [Nat.cast_add,Nat.cast_add,mul_add _ (_+_),Real.exp_add] at hu
    unfold price m
    have hr := d.radius_pos
    apply (mul_le_mul_of_nonneg_left hu (by positivity :
      0 ≤ ‖a i‖ * d.radius^(w i).length)).trans_eq
    ring
  have ht := hs.mul_left m
  have hu := Summable.of_nonneg_of_le (fun _ => price_nonneg _ _ _ _ _) hi ht
  refine ⟨I,w,a,hu,(hu.tsum_le_tsum hi ht).trans ?_,he⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left h (Real.exp_pos _).le

end XuGap.Su2Construction.Network
end
