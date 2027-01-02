import Su2Exchange.Stiffness

/-! Face incidence counted with multiplicity. The estimate includes repeated and oppositely oriented links. -/
noncomputable section
open MeasureTheory Finset Filter
open scoped BigOperators
namespace XuGap.Su2Construction.Exchange
set_option maxHeartbeats 650000
set_option maxRecDepth 3000

variable {I E : Type} [Fintype I] [DecidableEq I]

open XuGap.Su2Construction.Block XuGap.Su2Construction.Quartic
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open SeaRoots OriginalMeasure OriginalMeasure.Occupied WardGram
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
open scoped Classical Matrix Matrix.L2OpNorm ComplexConjugate
attribute [local instance] slot_nonzero
variable {n : ℕ}
open Network Fine Weighted
variable [NeZero n] {β m : ℝ} {d : Window} {V : Config n} {z : Remaining n → SU2}
variable {s : ℝ} {f : Slot (n*3) → (Remaining n → SU2) → ℝ}
variable {p : I → Site (n*3)} {J N : ℕ} {D : ℝ}
variable {Y : Type} {P : (I → Y) → Remaining n → SU2} {u : Y → ℝ} {R δ : ℝ}


def faceTotal (f : Link n → ℝ) (x : Site n) (μ ν : Fin 4) :=
  f (x,μ) + f (advance x μ,ν) + f (advance x ν,μ) + f (x,ν)

theorem face_total (f : Link n → ℝ) :
    ∑ x, ∑ μ, ∑ ν, faceTotal f x μ ν = 16 * ∑ e, f e := by
  have h (i j : Fin 4) : (∑ x, f (advance x i,j)) = ∑ x, f (x,j) :=
    Equiv.sum_comp (advancePerm (n:=n) i) (fun x => f (x,j))
  have h1 : (∑ i : Fin 4, ∑ _ : Fin 4, ∑ x, f (x,i)) = 4 * ∑ e, f e := by
    rw [Fintype.sum_prod_type, sum_comm (s:=univ) (t:=univ) (f:=fun x i => f (x,i))]
    simp [sum_const,nsmul_eq_mul, mul_sum]
  have h2 : (∑ _ : Fin 4, ∑ i : Fin 4, ∑ x, f (x,i)) = 4 * ∑ e, f e := by
    rw [sum_comm,h1]
  rw [sum_comm]
  simp_rw [sum_comm (s:=univ) (t:=univ) (f:=fun (x : Site n) ν => faceTotal f x _ ν)]
  simp only [faceTotal,sum_add_distrib,h,h1,h2]
  ring

omit [NeZero n] in
def linkSq (v : Remaining n → Four) (e : Link (n*3)) :=
  ∑ l : Remaining n, if l.val.val = e then ‖v l‖^2 else 0

omit [NeZero n] in
theorem linkSq_pos (v : Remaining n → Four) (e : Link (n*3)) : 0 ≤ linkSq v e :=
  sum_nonneg fun _ _ => ite_nonneg (sq_nonneg _) le_rfl

omit [NeZero n] in
theorem linkSq_entry (v : Remaining n → Four) (e : Remaining n) :
    linkSq v e.val.val = ‖v e‖^2 := by
  unfold linkSq
  rw [sum_eq_single e,if_pos rfl]
  · intro l _ hl
    exact if_neg (fun h => hl (Subtype.ext (Subtype.ext h)))
  · exact fun h => (h (mem_univ e)).elim

omit [NeZero n] in
theorem linkSq_sum (v : Remaining n → Four) : (∑ e, linkSq v e) = ∑ e, ‖v e‖^2 := by
  unfold linkSq
  rw [sum_comm]
  simp

theorem faceSum_pos (v : Remaining n → Four) (y : Site (n*3)) (μ ν : Fin 4) :
    0 ≤ faceTotal (linkSq v) y μ ν := by
  exact add_nonneg (add_nonneg (add_nonneg (linkSq_pos _ _) (linkSq_pos _ _))
    (linkSq_pos _ _)) (linkSq_pos _ _)

theorem local_radius (v : Remaining n → Four) (y : Site (n*3)) (μ ν : Fin 4)
    (l : Remaining n) (hl : l.val.val ∈ perimeter y μ ν) :
    ‖v l‖ ≤ Real.sqrt (faceTotal (linkSq v) y μ ν) := by
  apply Real.le_sqrt_of_sq_le
  rw [← linkSq_entry]
  have h₁ := linkSq_pos v (y,μ)
  have h₂ := linkSq_pos v (advance y μ,ν)
  have h₃ := linkSq_pos v (advance y ν,μ)
  have h₄ := linkSq_pos v (y,ν)
  simp only [perimeter,mem_insert,mem_singleton] at hl
  unfold faceTotal
  rcases hl with h|h|h|h <;> rw [h] <;> linarith

end XuGap.Su2Construction.Exchange
end

/-! The two ends of the quadratic estimate are independent of the lattice size and the fixed coarse connection. -/
noncomputable section
open MeasureTheory Finset Filter
open scoped BigOperators
namespace XuGap.Su2Construction.Exchange
set_option maxHeartbeats 650000
set_option maxRecDepth 3000

variable {I E : Type} [Fintype I] [DecidableEq I]

open XuGap.Su2Construction.Block XuGap.Su2Construction.Quartic
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open SeaRoots OriginalMeasure OriginalMeasure.Occupied WardGram
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
open scoped Classical Matrix Matrix.L2OpNorm ComplexConjugate
attribute [local instance] slot_nonzero
variable {n : ℕ}
open Network Fine Weighted
variable [NeZero n] {β m : ℝ} {d : Window} {V : Config n} {z : Remaining n → SU2}
variable {s : ℝ} {f : Slot (n*3) → (Remaining n → SU2) → ℝ}
variable {p : I → Site (n*3)} {J N : ℕ} {D : ℝ}
variable {Y : Type} {P : (I → Y) → Remaining n → SU2} {u : Y → ℝ} {R δ : ℝ}


theorem linear_cap (V : Config n) (v : Remaining n → Four) (y : Site (n*3)) (μ ν : Fin 4) :
    ‖faceLinear V y μ ν v‖ ≤ 8 * Real.sqrt (faceTotal (linkSq v) y μ ν) := by
  let r := Real.sqrt (faceTotal (linkSq v) y μ ν)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  let t := 1/(2*(r+1))
  have ht : 0 < t := by unfold t; positivity
  have htr : t*r ≤ 1/2 := by
    rw [show t = 1/(2*(r+1)) from rfl,div_mul_eq_mul_div]
    exact (div_le_iff₀ (by positivity : 0 < 2*(r+1))).mpr (by linarith)
  have h : ‖faceLinear V y μ ν (t • v)‖ ≤ 2*4*(t*r) :=
    (physical_face V (t • v) (mul_nonneg ht.le hr) htr y μ ν (fun l hl => by
      rw [Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_pos ht]
      exact mul_le_mul_of_nonneg_left (local_radius v y μ ν l hl) ht.le)).linear
  rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos ht] at h
  apply le_of_mul_le_mul_left _ ht
  exact h.trans_eq (by dsimp only [r]; ring)

theorem linear_action_cap (V : Config n) (v : Remaining n → Four) (y : Site (n*3))
    (μ ν : Fin 4) :
    linearAction V v y μ ν ≤ 128 * faceTotal (linkSq v) y μ ν := by
  rw [linearAction]
  split_ifs
  · apply (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (linear_cap V v y μ ν) 2) (by norm_num : (0:ℝ)≤2)).trans_eq
    rw [mul_pow,Real.sq_sqrt (faceSum_pos _ _ _ _)]
    ring
  exact mul_nonneg (by norm_num) (faceSum_pos _ _ _ _)

theorem incidence_sum (v : Remaining n → Four) :
    (∑ x, ∑ a : Site 3, ∑ μ, ∑ ν, faceTotal (linkSq v) (cells n (x,a)) μ ν) =
      16 * ∑ e, ‖v e‖^2 := by
  have h := face_total (linkSq v)
  rw [← (cells n).sum_comp,Fintype.sum_prod_type,linkSq_sum] at h
  exact h

theorem stiffness_upper (V : Config n) (v : Remaining n → Four) :
    stiffness V v ≤ 2049 * ∑ e, ‖v e‖^2 := by
  have h1 : (∑ e, normalLink (baseFree V e) (v e) ^ 2) ≤ ∑ e, ‖v e‖^2 := by
    apply sum_le_sum
    intro e _
    rw [split_sq (baseFree V e)]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have h2 : (∑ x, linearCell V v x) ≤
      128 * ∑ x, ∑ a : Site 3, ∑ μ, ∑ ν, faceTotal (linkSq v) (cells n (x,a)) μ ν := by
    simp only [linearCell,mul_sum]
    exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => sum_le_sum fun _ _ =>
      sum_le_sum fun _ _ => linear_action_cap _ _ _ _ _
  rw [incidence_sum] at h2
  exact (add_le_add h1 h2).trans_eq (by ring)

end XuGap.Su2Construction.Exchange
end

/-! The full affine face keeps the coarse curvature term. Its nonlinear error is charged to incident links. -/
noncomputable section
open MeasureTheory Finset Filter
open scoped BigOperators
namespace XuGap.Su2Construction.Exchange
set_option maxHeartbeats 650000
set_option maxRecDepth 3000

variable {I E : Type} [Fintype I] [DecidableEq I]

open XuGap.Su2Construction.Block XuGap.Su2Construction.Quartic
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open SeaRoots OriginalMeasure OriginalMeasure.Occupied WardGram
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
open scoped Classical Matrix Matrix.L2OpNorm ComplexConjugate
attribute [local instance] slot_nonzero
variable {n : ℕ}
open Network Fine Weighted
variable [NeZero n] {β m : ℝ} {d : Window} {V : Config n} {z : Remaining n → SU2}
variable {s : ℝ} {f : Slot (n*3) → (Remaining n → SU2) → ℝ}
variable {p : I → Site (n*3)} {J N : ℕ} {D : ℝ}
variable {Y : Type} {P : (I → Y) → Remaining n → SU2} {u : Y → ℝ} {R δ : ℝ}


def affineAction (V : Config n) (v : Remaining n → Four)
    (y : Site (n*3)) (μ ν : Fin 4) :=
  if μ < ν then 2 * ‖1 - plaquette (baseLink V) y μ ν - faceLinear V y μ ν v‖^2 else 0

def affineEnergy (V : Config n) (v : Remaining n → Four) :=
  (∑ e, (normalLink (baseFree V e) (v e))^2) +
    ∑ x, ∑ a : Site 3, ∑ μ, ∑ ν, affineAction V v (cells n (x,a)) μ ν

def exactEnergy (V : Config n) (v : Remaining n → Four) :=
  (∑ e, (‖asFour (baseFree V e) + v e‖ - 1)^2) +
    ∑ x, cellAction (slice V (centeredField V v)) x

theorem radial_difference_sq (a : SU2) (v : Four) :
    |(‖asFour a + v‖ - 1)^2 - (normalLink a v)^2| ≤ ‖v‖ * ‖v‖^2 := by
  have h1 : |‖asFour a + v‖ - 1| ≤ ‖v‖ := by
    simpa only [asFour_norm,add_sub_cancel_left] using abs_norm_sub_norm_le (asFour a + v) (asFour a)
  have h2 : |normalLink a v| ≤ ‖v‖ := by
    simpa only [normalLink,asFour_norm,one_mul] using abs_real_inner_le_norm (asFour a) v
  rw [abs_sub_comm, sq_sub_sq, abs_mul]
  apply (mul_le_mul ((abs_add_le _ _).trans (add_le_add h2 h1)) (scalar_error a v)
    (abs_nonneg _) (by positivity)).trans_eq
  ring

variable {r ε : ℝ} {v : Remaining n → Four}

theorem affine_error (hV : SmallCoarse V ε) (hv : ∀ l, ‖v l‖ ≤ r)
    (he : 0 ≤ ε) (hr : 0 ≤ r) (hr' : r ≤ 1/2) (x : Site n) (a : Site 3) (μ ν : Fin 4) :
    |actionAt (slice V (centeredField V v)) (cells n (x,a)) μ ν -
      affineAction V v (cells n (x,a)) μ ν| ≤
      (136 * ε + 1088*r) * faceTotal (linkSq v) (cells n (x,a)) μ ν := by
  let y := cells n (x,a)
  let s := min r (Real.sqrt (faceTotal (linkSq v) y μ ν))
  have hs : 0 ≤ s := le_min hr (Real.sqrt_nonneg _)
  have hs' : s ≤ r := min_le_left _ _
  have hb : s^2 ≤ faceTotal (linkSq v) y μ ν :=
    (pow_le_pow_left₀ hs (min_le_right _ _) 2).trans_eq (Real.sq_sqrt (faceSum_pos _ _ _ _))
  rw [affineAction]
  split_ifs with h
  · apply (physical_energy V v hs (hs'.trans hr') y h
      (fun l hl => le_min (hv l) (local_radius v y μ ν l hl))).trans
    have hx := (base_size V x a h.ne).trans (hV x μ ν h)
    exact mul_le_mul (add_le_add (mul_le_mul_of_nonneg_left hx (by norm_num))
      (mul_le_mul_of_nonneg_left hs' (by norm_num))) hb (sq_nonneg _) (by positivity)
  rw [actionAt,if_neg h,sub_zero,abs_zero]
  exact mul_nonneg (by positivity) (faceSum_pos _ _ _ _)

end XuGap.Su2Construction.Exchange
end

/-! Uniform error for the original exponent on a fixed physical gauge fiber. -/
noncomputable section
open MeasureTheory Finset Filter
open scoped BigOperators
namespace XuGap.Su2Construction.Exchange
set_option maxHeartbeats 650000
set_option maxRecDepth 3000

variable {I E : Type} [Fintype I] [DecidableEq I]

open XuGap.Su2Construction.Block XuGap.Su2Construction.Quartic
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open SeaRoots OriginalMeasure OriginalMeasure.Occupied WardGram
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
open scoped Classical Matrix Matrix.L2OpNorm ComplexConjugate
attribute [local instance] slot_nonzero
variable {n : ℕ}
open Network Fine Weighted
variable [NeZero n] {β m : ℝ} {d : Window} {V : Config n} {z : Remaining n → SU2}
variable {s : ℝ} {f : Slot (n*3) → (Remaining n → SU2) → ℝ}
variable {p : I → Site (n*3)} {J N : ℕ} {D : ℝ}
variable {Y : Type} {P : (I → Y) → Remaining n → SU2} {u : Y → ℝ} {R δ : ℝ}


variable {r ε : ℝ} {v : Remaining n → Four}

theorem exact_error (hV : SmallCoarse V ε) (hv : ∀ l, ‖v l‖ ≤ r)
    (he : 0 ≤ ε) (hr : 0 ≤ r) (hr' : r ≤ 1/2) :
    |exactEnergy V v - affineEnergy V v| ≤
      (2176*ε + 17409*r) * ∑ e, ‖v e‖^2 := by
  let U := slice V (centeredField V v)
  have h₁ : |(∑ e, (‖asFour (baseFree V e) + v e‖ - 1)^2) -
      ∑ e, (normalLink (baseFree V e) (v e))^2| ≤ r * ∑ e, ‖v e‖^2 := by
    rw [← sum_sub_distrib,mul_sum]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ =>
      (radial_difference_sq _ _).trans (mul_le_mul_of_nonneg_right (hv e) (sq_nonneg _)))
  have h₂ : |(∑ x, cellAction U x) -
      ∑ x, ∑ a : Site 3, ∑ μ, ∑ ν, affineAction V v (cells n (x,a)) μ ν| ≤
      (136 * ε + 1088*r) * (16 * ∑ e, ‖v e‖^2) := by
    rw [← incidence_sum]
    simp only [cellAction,← sum_sub_distrib,mul_sum]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro x _
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro a _
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro μ _
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun ν _ => affine_error hV hv he hr hr' x a μ ν)
  rw [exactEnergy,affineEnergy,add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

theorem flat_affine (hV : SmallCoarse V 0) (v : Remaining n → Four) :
    affineEnergy V v = stiffness V v := by
  unfold affineEnergy stiffness linearCell
  refine congrArg (fun t => (∑ e, (normalLink (baseFree V e) (v e))^2) + t) ?_
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro μ _
  apply sum_congr rfl
  intro ν _
  rw [affineAction,linearAction]
  split_ifs with h
  · have h1 := (base_size V x a h.ne).trans (hV x μ ν h)
    rw [faceSize] at h1
    rw [norm_eq_zero.mp (le_antisymm h1 (norm_nonneg _)),zero_sub,norm_neg]
  rfl

theorem flat_error (hV : SmallCoarse V 0) (hv : ∀ l, ‖v l‖ ≤ r)
    (hr : 0 ≤ r) (hr' : r ≤ 1/2) :
    |exactEnergy V v - stiffness V v| ≤ 17409 * r * ∑ e, ‖v e‖^2 := by
  simpa only [flat_affine hV,mul_zero,zero_add] using exact_error hV hv le_rfl hr hr'

end XuGap.Su2Construction.Exchange
end
