import Paper.GaugeTransfer

/-! # One shift of the Wilson coupling and the remaining local error -/

namespace Paper.Occupied
open Matrix YM.CF YM.CF.Lat YM.CF.SU YM.CF.Fock YM.CF.Index.Section
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
attribute [local instance] opCStarAlgebra
noncomputable section
variable {N : ℕ+}

open MeasureTheory Filter
open scoped Topology

/-- Taylor's bound in squared chord distance, with one radius and
constant depending only on the one-variable function. -/
theorem trace_remainder {f : ℝ → ℝ} (p : ContDiffAt ℝ 2 f 0) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ s ∈ Set.Icc 0 r,
      |f s - (f 0 + s * _root_.deriv f 0)| ≤ C * s^2 := by
  obtain ⟨a,ha,b⟩ := Metric.mem_nhds_iff.mp (p.eventually (by norm_num))
  have j : 0 < a/2 := half_pos ha
  have t : ContDiffOn ℝ ((↑(1:ℕ) : WithTop ℕ∞) + 1) f (Set.Icc 0 (a/2)) := by
    norm_num
    intro y hy
    have d : dist y 0 < a := by
      rw [Real.dist_eq,sub_zero,abs_of_nonneg hy.1]
      exact hy.2.trans_lt (half_lt_self ha)
    have e : ContDiffAt ℝ 2 f y := b d
    exact e.contDiffWithinAt
  have h := t.continuousOn_iteratedDerivWithin (m:=1+1) (by norm_num) (uniqueDiffOn_Icc j)
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn h
  refine ⟨a/2,C,j,(norm_nonneg _).trans (hC 0 ⟨le_rfl,j.le⟩),fun s hs => ?_⟩
  have v := taylor_mean_remainder_bound (n:=1) j.le t hs hC
  rw [taylorWithinEval_succ f 0,taylor_within_zero_eval,
    show (0:ℕ)+1=1 by rfl,iteratedDerivWithin_one,
    (p.differentiableAt (by norm_num)).derivWithin (uniqueDiffOn_Icc j 0 ⟨le_rfl,j.le⟩)] at v
  simpa [Real.norm_eq_abs] using v

/-- In squared chord distance, the derivative of the logarithm of the
smooth trace cutoff is an additive change of the Wilson coupling. -/
theorem log_collar {c : SU2 → ℝ} (hc : IsCutoff c) :
    ∃ r C a : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ g : SU2, size g ≤ r →
      0 < c g ∧ |Real.log (c g) - (Real.log (c 1) + (size g)^2 * a)| ≤ C*(size g)^4 := by
  obtain ⟨f,hf,eq⟩ := hc.smooth
  have j : f 2 = c 1 := by
    rw [eq]
    simp
  let F := fun s : ℝ => Real.log (f (2-s))
  have t : ContDiffAt ℝ 2 F 0 := by
    apply ContDiffAt.log
    · exact ((hf.of_le (show (2:WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞) from
          WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top))).comp
        (contDiff_const.sub contDiff_id)).contDiffAt
    · simpa only [sub_zero,j] using hc.one.ne'
  obtain ⟨R,C,hR,hC,b⟩ := trace_remainder t
  obtain ⟨ρ,hρ,h⟩ := positive_collar hc
  refine ⟨min ρ (Real.sqrt R),C,_root_.deriv F 0,
    lt_min hρ (Real.sqrt_pos.mpr hR),hC,fun g hg => ⟨h g (le_min_iff.mp hg).1,?_⟩⟩
  have z : size g ^ 2 ≤ R := (pow_le_pow_left₀ (norm_nonneg _)
    (le_min_iff.mp hg).2 2).trans_eq (Real.sq_sqrt hR.le)
  have u := b _ ⟨sq_nonneg _,z⟩
  have e : F (size g^2) = Real.log (c g) := by rw [eq,Wilson.trace_loss]
  have w : F 0 = Real.log (c 1) := by simp [F,j]
  rw [e,w,← pow_mul] at u
  exact u
open YM.WilsonStartup YM.Wilson YM.CF.Reef YM.RG
open YM.Lattice (Face Per faceValue PlaqAxes)

/-- A single shift of the inverse coupling pays the linear term in squared
distance. Constants work for every volume, action coefficient and coupling. -/
theorem face_shift {c : SU2 → ℝ} (hc : IsCutoff c) :
    ∃ r C a : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ (b : Clip), b.direct ≤ 1 →
      ∀ β : ℝ, 0 ≤ β → ∀ g : SU2, size g ≤ r → 0 < c g ∧
      |(-β * flowPrice b (toE g)) -
        ((β + 2*a)/2 * ((trace g.val).re - 2) + Real.log (c g / c 1))| ≤
        C * size g^4 + β * (1-b.direct) * size g^6 / 16 := by
  obtain ⟨r,C,a,hr,hC,h⟩ := log_collar hc
  refine ⟨r,C,a,hr,hC,fun b hb β hβ g hg => ?_⟩
  obtain ⟨q,w⟩ := h g hg
  refine ⟨q,?_⟩
  have e : group.price (toE g) = size g^2/2 := by
    rw [← chord_size,group.chord_price]; ring
  have n := mul_nonneg hβ (sub_nonneg.mpr hb)
  have z := surplus_bounds (toE g)
  rw [chord_size] at z
  have bnd := mul_le_mul_of_nonneg_left z.2 n
  have pos := mul_nonneg n ((by positivity : 0 ≤ size g^6/32).trans z.1)
  rw [Real.log_div q.ne' hc.one.ne',Wilson.trace_loss,flowPrice,e,Design.bulk]
  have nz : 0 ≤ β*(1-b.direct)*size g^6 := mul_nonneg n (by positivity)
  apply abs_le.mpr
  constructor
  · linarith only [(abs_le.mp w).2,pos,nz]
  linarith only [(abs_le.mp w).1,bnd]

/-- Reindex the target product without doubling the orientations. -/
theorem wilson_faces (β : ℝ) (c : SU2 → ℝ) (U : GaugeField N) :
    wilsonWeight β c U = ∏ p : Face (Per N),
      let g := plaquette U p.1 p.2.val.1 p.2.val.2
      Real.exp (β/2 * (trace g.val).re) * c g := by
  unfold wilsonWeight
  rw [Fintype.prod_prod_type,Fintype.prod_prod_type (α₁:=YM.Four (Per N)) (α₂:=PlaqAxes)]
  refine Finset.prod_congr rfl fun x _ => ?_
  simp only
  rw [← Finset.prod_filter]
  exact Finset.prod_subtype _ (p:=fun v : Fin 4 × Fin 4 => v.1 < v.2)
    (fun _ => by simp) _

theorem wilson_log {c : SU2 → ℝ} (hc : IsCutoff c) (β : ℝ) (U : GaugeField N)
    (h : ∀ p : Face (Per N), 0 < c (plaquette U p.1 p.2.val.1 p.2.val.2)) :
    Real.log (wilsonWeight β c U / wilsonWeight β c (trivialField N)) =
      ∑ p : Face (Per N),
        let g := plaquette U p.1 p.2.val.1 p.2.val.2
        β/2 * ((trace g.val).re - 2) + Real.log (c g / c 1) := by
  rw [wilson_faces,wilson_faces,← Finset.prod_div_distrib]
  simp only [plaquette_trivial]
  rw [Real.log_prod]
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [Real.log_div (mul_pos (Real.exp_pos _) (h p)).ne' (mul_pos (Real.exp_pos _) hc.one).ne',
        Real.log_mul (Real.exp_pos _).ne' (h p).ne', Real.log_mul (Real.exp_pos _).ne' hc.one.ne',
        Real.log_div (h p).ne' hc.one.ne',Real.log_exp,Real.log_exp]
    simp
    ring
  exact fun p _ => (div_pos (mul_pos (Real.exp_pos _) (h p))
    (mul_pos (Real.exp_pos _) hc.one)).ne'

/-- Fixed smooth cutoff and one additive shift for the whole sequence.
The extensive factor is explicit, so this estimate alone cannot compare
the continuum limits. -/
theorem common_weight {c : SU2 → ℝ} (hc : IsCutoff c) :
    ∃ r C a : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ (b : Clip), b.direct ≤ 1 →
    ∀ β : ℝ, 0 ≤ β → ∀ t : ℝ, t ≤ r →
    ∀ N : ℕ+, ∀ U ∈ hardSet (N*2) t, 0 < wilsonWeight (β+2*a) c U ∧
      |(-β * ∑ p : Face (Per (N*2)), flowPrice b (faceValue (fieldEquiv _ U) p)) -
        Real.log (wilsonWeight (β+2*a) c U / wilsonWeight (β+2*a) c (trivialField (N*2)))| ≤
      96 * (N.val:ℝ)^4 * (C*t^4 + β * (1-b.direct) * t^6 / 16) := by
  obtain ⟨r,C,a,hr,hC,f⟩ := face_shift hc
  refine ⟨r,C,a,hr,hC,fun b hb β hβ t ht N U h => ?_⟩
  have ok := f b hb β hβ
  refine ⟨positive_on_mask _ (fun g e => (ok g (e.trans ht)).1) h,?_⟩
  have m (p : Face (Per (N*2))) :
      size (plaquette U p.1 p.2.val.1 p.2.val.2) ≤ t := by
    rw [← chord_face]; exact h p
  rw [wilson_log hc _ _ (fun p => (ok _ ((m p).trans ht)).1),
    Finset.mul_sum,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ (C*t^4 + β*(1-b.direct)*t^6/16) ?_).trans_eq ?_
  swap
  · rw [Finset.card_univ,face_count,nsmul_eq_mul]
    push_cast
    rfl
  intro p _
  have q : faceValue (fieldEquiv _ U) p = toE (plaquette U p.1 p.2.val.1 p.2.val.2) :=
    around_to ..
  rw [q]
  refine (ok _ ((m p).trans ht)).2.trans (add_le_add ?_ ?_)
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (m p) 4) hC
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (m p) 6) (mul_nonneg hβ (sub_nonneg.mpr hb))) (by norm_num)

end
end Paper.Occupied
