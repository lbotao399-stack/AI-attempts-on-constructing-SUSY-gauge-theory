import Su2Exchange.Quadratic

/-! The quadratic face energy on a fixed fiber. Only the faces used in tree filling are needed for its lower bound. -/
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


def linearAction (V : Config n) (v : Remaining n → Four)
    (y : Site (n*3)) (μ ν : Fin 4) :=
  if μ < ν then 2 * ‖faceLinear V y μ ν v‖^2 else 0

def linearCell (V : Config n) (v : Remaining n → Four) (x : Site n) :=
  ∑ u : Site 3, ∑ μ, ∑ ν, linearAction V v (cells n (x,u)) μ ν

theorem action_nonneg (V : Config n) (v : Remaining n → Four)
    (y : Site (n*3)) (μ ν : Fin 4) : 0 ≤ linearAction V v y μ ν := by
  unfold linearAction
  split <;> positivity

theorem linear_nonneg (V : Config n) (v : Remaining n → Four) (x : Site n) :
    0 ≤ linearCell V v x :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => action_nonneg _ _ _ _ _

variable {x : Site n} {a : Site 3} {μ ν : Fin 4} {t : ℝ}

theorem linear_point (V : Config n) (v : Remaining n → Four) (x : Site n) (a : Site 3)
    (hlt : μ < ν) :
    ‖faceLinear V (cells n (x,a)) μ ν v‖ ≤ Real.sqrt (linearCell V v x / 2) := by
  have h : linearAction V v (cells n (x,a)) μ ν ≤ linearCell V v x := by
    apply (single_le_sum (f:=fun j => linearAction V v (cells n (x,a)) μ j)
      (fun _ _ => action_nonneg _ _ _ _ _) (mem_univ ν)).trans
    apply (single_le_sum (f:=fun i => ∑ j, linearAction V v (cells n (x,a)) i j)
      (fun _ _ => sum_nonneg fun _ _ => action_nonneg _ _ _ _ _) (mem_univ μ)).trans
    exact single_le_sum (f:=fun b => ∑ i, ∑ j, linearAction V v (cells n (x,b)) i j)
      (fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => action_nonneg _ _ _ _ _) (mem_univ a)
  rw [linearAction,if_pos hlt] at h
  exact Real.le_sqrt_of_sq_le (by linarith)

theorem scaled_face (V : Config n) (v : Remaining n → Four) (ht : 0 ≤ t)
    (hc : t * ‖v‖ ≤ 1/2) (x : Site n) (a : Site 3)
    (hlt : μ < ν) (ha : ¬ (coord a μ = 2 ∧ coord a ν = 2)) :
    faceSize (slice V (centeredField V (t • v))) (cells n (x,a)) μ ν ≤
      t * Real.sqrt (linearCell V v x / 2) + 34*(t * ‖v‖)^2 := by
  have h := (physical_face V (t • v) (mul_nonneg ht (norm_nonneg _)) hc
      (cells n (x,a)) μ ν (fun l _ => by
        rw [Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht]
        exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v l) ht)).rest
  rw [plaquette_group_matrix,plaquette_group_matrix,base_face V x a hlt.ne,if_neg ha] at h
  let y := cells n (x,a)
  let A := faceLinear V y μ ν (t • v)
  let B := plaquette (slice V (centeredField V (t • v))) y μ ν - 1
  have h1 : ‖A‖ ≤ t * Real.sqrt (linearCell V v x / 2) := by
    rw [show A = t • faceLinear V y μ ν v from map_smul (faceLinear V y μ ν) t v,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg ht]
    exact mul_le_mul_of_nonneg_left (linear_point V v x a hlt) ht
  have h2 : ‖B-A‖ ≤ 34*(t*‖v‖)^2 := h.trans_eq (by ring)
  rw [faceSize,norm_sub_rev]
  change ‖B‖ ≤ _
  exact (norm_le_norm_add_norm_sub' B A).trans (add_le_add h1 h2)

theorem scaled_faces (V : Config n) (v : Remaining n → Four) (ht : 0 ≤ t)
    (hc : t * ‖v‖ ≤ 1/2) (x : Site n) :
    Faces (slice V (centeredField V (t • v))) x
      (t * Real.sqrt (linearCell V v x / 2) + 34*(t * ‖v‖)^2) := by
  intro a μ ν hne ha
  rcases lt_or_gt_of_ne hne with h|h
  · exact scaled_face V v ht hc x a h (fun H => ha H.2)
  rw [swap_face]
  exact scaled_face V v ht hc x a h (fun H => ha H.1)

end XuGap.Su2Construction.Exchange
end

/-! A lower bound from actual nonlinear configurations on the same coarse fiber, including nontrivial holonomy. -/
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


open scoped Topology

theorem remove_scale {a b c d : ℝ}
    (h : ∀ t : ℝ, 0 < t → t*d ≤ 1/2 → t*a ≤ t*b + c*t^2) : a ≤ b := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have hh : Tendsto (fun t : ℝ => b + c*t) (𝓝[>] (0:ℝ)) (𝓝 b) := by
    simpa using (ht.const_mul c).const_add b
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hh
  have he : ∀ᶠ t in 𝓝[>] (0:ℝ), t*d < 1/2 :=
    (ht.mul_const d).eventually (gt_mem_nhds (by norm_num))
  filter_upwards [self_mem_nhdsWithin,he] with t ht' hs
  have hp : 0 < t := ht'
  exact le_of_mul_le_mul_left ((h t hp hs.le).trans_eq (by ring)) hp

theorem link_scale (a : SU2) {v : Four} {r : ℝ} (hv : ‖v‖ ≤ r) (hr : r ≤ 1/2) :
    ‖tangentLink a v‖ ≤ chordTwo a (chartLink a (asFour a + v)) + 5/2*r^2 := by
  have h := (expand_link a hv hr).rest
  have hx := norm_le_norm_add_norm_sub (fundamental (chartLink a (asFour a+v)) - fundamental a)
    (pack (tangentLink a v))
  rw [pack_norm] at hx
  rw [chordTwo,norm_sub_rev]
  exact hx.trans (add_le_add_left (h.trans_eq (by ring)) _)

theorem tangent_cell (V : Config n) (v : Remaining n → Four) (e : Remaining n) :
    ‖tangentLink (baseFree V e) (v e)‖ ≤ 18 * Real.sqrt (linearCell V v (cellOf e) / 2) := by
  apply remove_scale (d:=‖v‖) (c:=(18*34+5/2)*‖v‖^2)
  intro t ht hc
  have hv : ‖(t • v) e‖ ≤ t*‖v‖ := by
    rw [Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_pos ht]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v e) ht.le
  have hl := link_scale (baseFree V e) hv hc
  have hf := fill_free e (scaled_faces V v ht.le hc (cellOf e)) (by positivity)
  rw [Pi.smul_apply,tangent_scale,norm_smul,Real.norm_eq_abs,abs_of_pos ht] at hl
  apply hl.trans
  apply (add_le_add_right hf (5/2*(t*‖v‖)^2)).trans_eq
  ring

theorem tangent_point (V : Config n) (v : Remaining n → Four) (e : Remaining n) :
    ‖tangentLink (baseFree V e) (v e)‖^2 ≤ 162 * linearCell V v (cellOf e) := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (tangent_cell V v e) 2).trans_eq
  rw [mul_pow,Real.sq_sqrt (div_nonneg (linear_nonneg _ _ _) (by norm_num))]
  ring

end XuGap.Su2Construction.Exchange
end

/-! Positive lower bound in the four real coordinates. The radial term is fixed by the Haar disintegration. -/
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


def normalLink (a : SU2) (v : Four) : ℝ := @inner ℝ Four _ (asFour a) v

theorem split_sq (a : SU2) (v : Four) :
    ‖v‖^2 = (normalLink a v)^2 + ‖tangentLink a v‖^2 := by
  unfold tangentLink normalLink
  rw [norm_sub_sq_real,real_inner_smul_right,real_inner_comm v (asFour a),
    norm_smul,Real.norm_eq_abs,asFour_norm,mul_one,sq_abs]
  ring

theorem weighted_linear (V : Config n) (v : Remaining n → Four) (a : Site n → ℝ)
    (ha : ∀ x, 0 ≤ a x) :
    ∑ e, a (cellOf e) * ‖tangentLink (baseFree V e) (v e)‖^2 ≤
      52488 * ∑ x, a x * linearCell V v x := by
  rw [← sum_fiberwise univ cellOf,mul_sum]
  apply sum_le_sum
  intro x _
  have ht := sum_le_sum (s:=univ.filter fun e : Remaining n => cellOf e = x)
    (fun e he => mul_le_mul_of_nonneg_left (tangent_point V v e) (ha (cellOf e)))
  apply ht.trans
  apply le_trans (sum_congr rfl (g:=fun _ => a x * (162 * linearCell V v x))
    (fun e he => by rw [(mem_filter.mp he).2])).le
  rw [sum_const,nsmul_eq_mul]
  have hc : ((univ.filter fun e : Remaining n => cellOf e = x).card : ℝ) ≤ 324 := by
    exact_mod_cast count_cell x univ
  exact (mul_le_mul_of_nonneg_right hc
    (mul_nonneg (ha x) (mul_nonneg (by norm_num) (linear_nonneg _ _ _)))).trans_eq (by ring)

def stiffness (V : Config n) (v : Remaining n → Four) :=
  (∑ e, (normalLink (baseFree V e) (v e))^2) + ∑ x, linearCell V v x

theorem weighted_lower (V : Config n) (v : Remaining n → Four) (a : Site n → ℝ)
    (ha : ∀ x, 0 ≤ a x) :
    ∑ e, a (cellOf e) * ‖v e‖^2 ≤
      52488 * ((∑ e, a (cellOf e) * (normalLink (baseFree V e) (v e))^2) +
        ∑ x, a x * linearCell V v x) := by
  have h := sum_congr (s₁:=univ) rfl fun e _ =>
    congrArg (fun z : ℝ => a (cellOf e)*z) (split_sq (baseFree V e) (v e))
  simp only [mul_add,sum_add_distrib] at h
  rw [h,mul_add]
  refine add_le_add (le_mul_of_one_le_left ?_ (by norm_num)) (weighted_linear V v a ha)
  exact sum_nonneg fun i _ => mul_nonneg (ha _) (sq_nonneg _)

theorem stiffness_lower (V : Config n) (v : Remaining n → Four) :
    ∑ e, ‖v e‖^2 ≤ 52488 * stiffness V v := by
  simpa only [one_mul,stiffness] using weighted_lower V v (fun _ => 1) (by simp)

end XuGap.Su2Construction.Exchange
end
