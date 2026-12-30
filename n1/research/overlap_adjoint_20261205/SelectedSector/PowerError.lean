import XuGap.NativeOriginalB7FiniteConstraints948
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Constants, onsets and positive powers may vary between individual
spectators and angles. Only a finite list of the actual constraints
enters the uniform estimate in coefficient space. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 900000

variable {D E : Type} [NormedAddCommGroup D] [NormedAddCommGroup E]
    {x y : ℝ → D}

def PowerError (x : ℝ → D) : Prop :=
  ∃ b δ : ℝ, 0 ≤ b ∧ 0 < δ ∧ ∀ᶠ t in atTop, ‖x t‖ ≤ b * Real.exp (-δ*t)

theorem PowerError.zero : PowerError (fun _ => (0:D)) :=
  ⟨0,1,le_rfl,zero_lt_one,Eventually.of_forall fun _ => by simp⟩

theorem PowerError.to_zero (h : PowerError x) : Tendsto x atTop (𝓝 0) := by
  obtain ⟨b,δ,_,hδ,he⟩ := h
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hh := Real.tendsto_exp_atBot.comp
    (tendsto_const_nhds (x:=-δ) |>.neg_mul_atTop (neg_lt_zero.mpr hδ) tendsto_id)
  apply squeeze_zero' (Eventually.of_forall fun t => norm_nonneg (x t)) he
  simpa only [mul_zero] using hh.const_mul b

theorem PowerError.control {z : ℝ → E} {c : ℝ} (h : PowerError x)
    (hc : 0 ≤ c) (e : ∀ t, ‖z t‖ ≤ c * ‖x t‖) : PowerError z := by
  obtain ⟨b,δ,hb,hδ,h⟩ := h
  refine ⟨c*b,δ,mul_nonneg hc hb,hδ,h.mono fun t ht => ?_⟩
  rw [mul_assoc]
  exact (e t).trans (mul_le_mul_of_nonneg_left ht hc)

theorem PowerError.add (h : PowerError x) (g : PowerError y) :
    PowerError (fun t => x t + y t) := by
  obtain ⟨b,δ,hb,hδ,h⟩ := h
  obtain ⟨c,γ,hc,hγ,g⟩ := g
  refine ⟨b+c,min δ γ,add_nonneg hb hc,lt_min hδ hγ,?_⟩
  filter_upwards [h,g,eventually_ge_atTop 0] with t ht gt h0
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add
    (ht.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) h0)) hb))
    (gt.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) h0)) hc)))

theorem PowerError.sub (h : PowerError x) (g : PowerError y) :
    PowerError (fun t => x t - y t) := by
  simp_rw [sub_eq_add_neg]
  exact h.add (g.control zero_le_one (fun t => by simp))

theorem PowerError.finset {ι : Type} (s : Finset ι) {z : ι → ℝ → D}
    (h : ∀ i, PowerError (z i)) : PowerError (fun t => ∑ i ∈ s, z i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using PowerError.zero (D:=D)
  | insert i u hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

theorem PowerError.coord {ι : Type} [Fintype ι] {z : ℝ → ι → ℂ}
    (h : ∀ i, PowerError (fun t => z t i)) : PowerError z := by
  let B := Pi.basisFun ℂ ι
  have he : (fun t => ∑ i, z t i • B i) = z := by
    funext t
    simpa only [B,Pi.basisFun_repr] using B.sum_repr (z t)
  apply he ▸ (PowerError.finset Finset.univ (z:=fun i t => z t i • B i) _)
  exact fun i => (h i).control (norm_nonneg (B i)) fun t => by rw [norm_smul,mul_comm]

#print axioms XuGap.SelectedSector.PowerError
#print axioms XuGap.SelectedSector.PowerError.zero
#print axioms XuGap.SelectedSector.PowerError.to_zero
#print axioms XuGap.SelectedSector.PowerError.control
#print axioms XuGap.SelectedSector.PowerError.add
#print axioms XuGap.SelectedSector.PowerError.sub
#print axioms XuGap.SelectedSector.PowerError.finset
#print axioms XuGap.SelectedSector.PowerError.coord
end XuGap.SelectedSector
