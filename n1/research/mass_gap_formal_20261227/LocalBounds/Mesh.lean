import LocalBounds.Null
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Joint spectral approximations in operator norm

A finite cover is chosen inside the actual compact momentum set.
Assign each spectral label to the first ball containing its momentum.
The resulting sets are disjoint and measurable, so contraction holds
at every translation. A pointwise small phase error is uniform on the
cells for each fixed translation, with no bound on total variation.
-/
noncomputable section
open Filter Topology MeasureTheory Set Classical
open scoped InnerProductSpace
namespace XuGap
namespace Compose
end Compose
open Compose

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 4500

local notation "Op" H:max => H →L[ℂ] H
variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [MeasurableSpace X] {ν : Measure X} {K : Set Momentum} {ε E : ℝ}

private theorem center_cover (hc : IsCompact K) (hε : 0 < ε) :
    ∃ n : ℕ, ∃ p : Fin n → Momentum, (∀ i, p i ∈ K) ∧
      ∀ x ∈ K, ∃ i, dist x (p i) < ε := by
  classical
  obtain ⟨s,hs⟩ := hc.elim_finite_subcover (fun i : K => Metric.ball (i : Momentum) ε)
    (fun _ => Metric.isOpen_ball)
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,Metric.mem_ball_self hε⟩)
  refine ⟨s.card,fun i => (s.equivFin.symm i).val.val,fun i => (s.equivFin.symm i).val.property,?_⟩
  intro x hx
  obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp (hs hx)
  refine ⟨s.equivFin ⟨i,hi⟩,?_⟩
  dsimp only
  rw [Equiv.symm_apply_apply]
  exact hx

private def cell {n : ℕ} (p : Fin n → Momentum) (ε : ℝ) (i : Fin n) :=
  Metric.ball (p i) ε \ ⋃ j : Fin n, ⋃ _ : j < i, Metric.ball (p j) ε

private theorem measurable_cell {n : ℕ} (p : Fin n → Momentum) (ε : ℝ) (i : Fin n) :
    MeasurableSet (cell p ε i) :=
  Metric.isOpen_ball.measurableSet.diff
    (isOpen_iUnion (fun _ => isOpen_iUnion (fun _ => Metric.isOpen_ball))).measurableSet

private theorem first_cell {n : ℕ} {p : Fin n → Momentum} {x : Momentum}
    (h : ∃ i, dist x (p i) < ε) :
    ∃ i, x ∈ cell p ε i ∧ ∀ j, j ≠ i → x ∉ cell p ε j := by
  classical
  let s := Finset.univ.filter (fun i => dist x (p i) < ε)
  have mem (i : Fin n) : i ∈ s ↔ dist x (p i) < ε := by simp [s]
  obtain ⟨i,hi,hmin⟩ := s.exists_min_image id
    (by obtain ⟨i,hi⟩ := h; exact ⟨i,(mem i).mpr hi⟩)
  have near := (mem i).mp hi
  refine ⟨i,⟨near,?_⟩,?_⟩
  · intro hz
    obtain ⟨j,hj,hball⟩ := mem_iUnion₂.mp hz
    exact not_le_of_gt hj (hmin j ((mem j).mpr hball))
  · intro j hj hz
    exact hz.2 (mem_iUnion₂.mpr ⟨i,lt_of_le_of_ne (hmin j ((mem j).mpr hz.1)) hj.symm,near⟩)

private theorem phase_error (x : Spacetime) {p q : Momentum}
    (h : dist p q < ε) (hs : ‖coordinates.symm x‖ * ε ≤ 1) :
    ‖D2.phase x q - D2.phase x p‖ ≤ 2 * (‖coordinates.symm x‖ * ε) := by
  let z := (↑⟪coordinates.symm x,q-p⟫_ℝ : ℂ) * Complex.I
  have hz : ‖z‖ ≤ ‖coordinates.symm x‖ * ε := by
    rw [dist_eq_norm,norm_sub_rev] at h
    unfold z
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real]
    exact (norm_inner_le_norm (𝕜 := ℝ) _ _).trans
      (mul_le_mul_of_nonneg_left h.le (norm_nonneg _))
  have eq : D2.phase x q - D2.phase x p = (Complex.exp z - 1) * D2.phase x p := by
    rw [sub_mul,one_mul,D2.phase,D2.phase,← Complex.exp_add]
    unfold z
    rw [inner_sub_right,Complex.ofReal_sub,sub_mul,sub_add_cancel]
  rw [eq,norm_mul,D2.phase_norm,mul_one]
  exact (Complex.norm_exp_sub_one_le (hz.trans hs)).trans
    (mul_le_mul_of_nonneg_left hz (by norm_num))

variable (W : H ≃ₗᵢ[ℂ] Lp ℂ 2 ν) (k : X → Momentum) (U : Set X) (P : Set Momentum → Op H)

private theorem sum_values {m : ℕ} (v : Fin m → H) (s : Finset (Fin m)) :
    ∀ᵐ a ∂ν, W (∑ i ∈ s, v i) a = ∑ i ∈ s, W (v i) a := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,map_zero]
    filter_upwards [Lp.coeFn_zero ℂ 2 ν] with a h
    rw [h,Finset.sum_empty]
    rfl
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,map_add]
    filter_upwards [ih,Lp.coeFn_add (W (v i)) (W (∑ j ∈ s, v j))] with a h ha
    rw [ha,Pi.add_apply,h,Finset.sum_insert hi]

private theorem diagonal_mesh (hc : IsCompact K) (hb : ∀ p ∈ K, ‖p‖ ≤ 2*E)
    (hk : ∀ v, ∀ᵐ a ∂ν, a ∈ U → k a ∈ K ∨ W v a = 0)
    (hP : ∀ B, MeasurableSet B → ∀ v, ∀ᵐ a ∂ν,
      W (P B v) a = if a ∈ U ∧ k a ∈ B then W v a else 0)
    (hε : 0 < ε) :
    ∃ R : D2.Mesh H E, (∀ i, R.p i ∈ K) ∧
      ∀ x v, ∀ᵐ a ∂ν, (W (R.atX x v) a = 0 ∧ (a ∉ U ∨ W v a = 0)) ∨
        (a ∈ U ∧ ∃ i, dist (k a) (R.p i) < ε ∧
          W (R.atX x v) a = D2.phase x (R.p i) * W v a) := by
  classical
  obtain ⟨n,p,hp,cover⟩ := center_cover hc hε
  let R : D2.Mesh H E := ⟨n,p,fun i => P (cell p ε i),fun i => hb _ (hp i)⟩
  refine ⟨R,hp,?_⟩
  intro x v
  let f (i : Fin n) := D2.phase x (p i) • P (cell p ε i) v
  have read (i : Fin n) : ∀ᵐ a ∂ν, W (f i) a =
      if a ∈ U ∧ k a ∈ cell p ε i then D2.phase x (p i) * W v a else 0 := by
    unfold f
    rw [map_smul]
    filter_upwards [Lp.coeFn_smul (D2.phase x (p i)) (W (P (cell p ε i) v)),
      hP _ (measurable_cell p ε i) v] with a h he
    rw [h,Pi.smul_apply,he,smul_eq_mul]
    split <;> simp
  have eq : R.atX x v = ∑ i, f i := by
    rw [D2.Mesh.atX,ContinuousLinearMap.sum_apply]
    rfl
  rw [eq]
  filter_upwards [sum_values W f Finset.univ,ae_all_iff.mpr read,hk v] with a h hr hu
  rw [h]
  by_cases ha : a ∈ U
  · rcases hu ha with hv|hv
    · obtain ⟨i,hi,hj⟩ := first_cell (cover _ hv)
      refine Or.inr ⟨ha,i,hi.1,?_⟩
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ ne => ?_)]
      · rw [hr,if_pos ⟨ha,hi⟩]
      · rw [hr,if_neg (fun k => hj j ne k.2)]
    · refine Or.inl ⟨Finset.sum_eq_zero (fun j _ => ?_),Or.inr hv⟩
      rw [hr,hv,mul_zero,ite_self]
  · exact Or.inl ⟨Finset.sum_eq_zero (fun j _ => by rw [hr,if_neg (fun h => ha h.1)]),Or.inl ha⟩

/-- Truncation to an arbitrary spectral region. The region may be
the entire label space, including a zero-frequency complement. -/
theorem Compose.mesh_limit (hc : IsCompact K) (hb : ∀ p ∈ K, ‖p‖ ≤ 2*E)
    (hk : ∀ v, ∀ᵐ a ∂ν, a ∈ U → k a ∈ K ∨ W v a = 0)
    (hP : ∀ B, MeasurableSet B → ∀ v, ∀ᵐ a ∂ν,
      W (P B v) a = if a ∈ U ∧ k a ∈ B then W v a else 0)
    (L : Spacetime → Op H)
    (hL : ∀ x v, ∀ᵐ a ∂ν, W (L x v) a = if a ∈ U then D2.phase x (k a) * W v a else 0) :
    ∃ R : ℕ → D2.Mesh H E, (∀ n i, (R n).p i ∈ K) ∧
      (∀ n x, ‖(R n).atX x‖ ≤ 1) ∧ ∀ x, Tendsto (fun n => (R n).atX x) atTop (𝓝 (L x)) := by
  classical
  choose R center read using fun n : ℕ =>
    diagonal_mesh W k U P hc hb hk hP (by positivity : 0 < 1/((n:ℝ)+1))
  have dom {v w : H} {c : ℝ} (h : ∀ᵐ a ∂ν, ‖W v a‖ ≤ c * ‖W w a‖) : ‖v‖ ≤ c * ‖w‖ := by
    simpa only [W.norm_map] using Lp.norm_le_mul_norm_of_ae_le_mul h
  refine ⟨R,center,?_,?_⟩
  · intro n x
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => dom ?_
    filter_upwards [read n x v] with a ha
    rcases ha with ⟨h,_⟩|⟨_,i,_,h⟩
    · rw [h,norm_zero,one_mul]; exact norm_nonneg _
    · rw [h,norm_mul,D2.phase_norm]
  · intro x
    have h := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ‖coordinates.symm x‖
    rw [mul_zero] at h
    have hh := h.const_mul 2
    rw [mul_zero] at hh
    refine tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hh)
    filter_upwards [h.eventually (gt_mem_nhds zero_lt_one)] with n hn
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => dom ?_
    rw [ContinuousLinearMap.sub_apply,map_sub]
    filter_upwards [read n x v,hL x v,Lp.coeFn_sub (W ((R n).atX x v)) (W (L x v))]
      with a ha hl hs
    rw [hs,Pi.sub_apply,hl]
    rcases ha with ⟨hz,hz'⟩|⟨hu,i,hi,he⟩
    · rcases hz' with hu|hu
      · rw [if_neg hu,hz,sub_zero,norm_zero]; positivity
      · rw [hz,hu,mul_zero,ite_self,sub_zero,norm_zero]; positivity
    · rw [if_pos hu,he,← sub_mul,norm_mul]
      exact mul_le_mul_of_nonneg_right (phase_error x hi hn.le) (norm_nonneg _)

/-- The two approximations can be chosen independently, from the
same spectral measure. Out-of-band labels have momentum zero. -/
theorem Compose.resolution (T : Translations H)
    (hk : ∀ v, ∀ᵐ a ∂ν, ‖k a‖ ≤ 2*E ∨ W v a = 0)
    (hP : ∀ B, MeasurableSet B → ∀ v, ∀ᵐ a ∂ν,
      W (P B v) a = if k a ∈ B then W v a else 0)
    (hL : ∀ x v, ∀ᵐ a ∂ν, W (T.L x v) a = D2.phase x (k a) * W v a)
    (hR : ∀ x, T.R x = T.L (-x)) :
    Nonempty (D2.Resolution T E) := by
  let K := Metric.closedBall (0:Momentum) (2*E)
  have hc : IsCompact K := isCompact_closedBall _ _
  have ball (z : Momentum) : z ∈ K ↔ ‖z‖ ≤ 2*E := by simp [K,Metric.mem_closedBall]
  obtain ⟨L,_,lb,ll⟩ := mesh_limit W k univ P hc (fun p hp => (ball p).mp hp)
    (fun v => (hk v).mono fun _ ha _ => ha.imp_left (ball _).mpr)
    (fun B hb v => by simpa using hP B hb v) T.L (fun x v => by simpa using hL x v)
  let Q := fun B : Set Momentum => P ((fun p => -p) ⁻¹' B)
  obtain ⟨R,_,rb,rl⟩ := mesh_limit W (fun a => -k a) univ Q hc (fun p hp => (ball p).mp hp)
    (fun v => (hk v).mono fun a ha _ => ha.imp_left fun h => (ball _).mpr (by rwa [norm_neg]))
    (fun B hb v => by simpa [Q] using hP _ (hb.preimage measurable_neg) v)
    T.R (fun x v => by
      rw [hR]
      simpa only [mem_univ,if_true,D2.phase,map_neg,inner_neg_left,inner_neg_right] using hL (-x) v)
  exact ⟨⟨L,R,lb,rb,ll,rl⟩⟩

#print axioms XuGap.Compose.mesh_limit
#print axioms XuGap.Compose.resolution
end XuGap
