import Cutoff.Comparison

/-! # Normalized changes on disjoint sets of plaquettes -/
noncomputable section
namespace Paper.FermionFiber
open MeasureTheory Filter Matrix YM YM.CF YM.WilsonStartup
open scoped Topology Matrix.Norms.L2Operator ComplexOrder

open Finset
variable {N : ℕ+} (β : ℝ) {c : SU2 → ℝ} {t θ : ℝ}
  {s r : Finset (FineFace N)} (d : Disjoint s r)
include d

lemma gain_union (θ : ℝ) (U : GaugeField (N*2)) :
    gain θ (s ∪ r) U = gain θ r U * gain θ s U := by
  rw [gain,gain,gain,sum_union d,add_comm,mul_add,Real.exp_add]

variable (h : IsCutoff c) (a : 0 < t) (q : 0 ≤ θ)
include h a q

lemma relative_kept :
    1 ≤ kept β c t θ (s ∪ r) / kept β c t θ s ∧
      kept β c t θ (s ∪ r) / kept β c t θ s ≤ Real.exp (θ * (r.card * (t^6/16))) := by
  have u := kept_pos β s h a q
  have i := (vacuum_sum (N:=N) h β).1
  have j := weighted_finite (gain_ct θ s) i
  have k := weighted_finite (gain_ct θ (s ∪ r)) i
  have p (U : GaugeField (N*2)) : 0 ≤ gain θ s U * vacuum N β c U :=
    mul_nonneg (by unfold gain; positivity) (vacuum_nonneg h β U)
  rw [one_le_div u,div_le_iff₀ u]
  constructor
  · exact integral_mono j.integrableOn k.integrableOn fun U => by
      dsimp only
      rw [gain_union d, mul_assoc]
      exact le_mul_of_one_le_left (p U) (one_le_gain r q U)
  rw [kept,kept,← integral_const_mul]
  refine integral_mono_ae k.integrableOn (j.integrableOn.const_mul _)
    ((ae_restrict_mem (hard_closed N t).measurableSet).mono fun U m => ?_)
  dsimp only
  rw [gain_union d, mul_assoc]
  exact mul_le_mul_of_nonneg_right (gain_bound r q m) (p U)

lemma gain_centered {U : GaugeField (N*2)} (m : U ∈ hard N t) :
    ‖(gain θ r U:ℂ) - ((kept β c t θ (s ∪ r) / kept β c t θ s : ℝ):ℂ)‖ ≤
      Real.exp (θ * (r.card * (t^6/16))) - 1 := by
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_le]
  have u := relative_kept β d h a q
  constructor
  · linarith only [u.2, one_le_gain r q U]
  linarith only [u.1, gain_bound r q m]

end Paper.FermionFiber
end

/-! ## One bound for arbitrary action changes away from the already corrected faces -/
noncomputable section
namespace Paper.FermionFiber
open MeasureTheory Filter Matrix YM YM.CF YM.WilsonStartup
open scoped Topology Matrix.Norms.L2Operator ComplexOrder

open Finset
variable {N : ℕ+} (β : ℝ) (c : SU2 → ℝ) (t θ : ℝ)
  (s : Finset (FineFace N)) (O : GaugeField (N*2) → Grassmann N)

/-- Take absolute values only after evaluating the ordered product. -/
def totalSource : ℝ :=
  (∫ U in hard N t, ‖(gain θ s U:ℂ) * ((wilsonWeight β c U:ℂ) * reading O U)‖
    ∂gaugeMeasure (N*2)) / ‖tilted β c t θ s 1‖

variable {c t θ s O} {r : Finset (FineFace N)}
  (d : Disjoint s r) (h : IsCutoff c) (a : 0 < t) (q : 0 ≤ θ)
include d h a q

lemma divisor_grows :
    ‖tilted β c t θ s 1‖ ≤ ‖tilted β c t θ (s ∪ r) 1‖ := by
  rw [tilted_one β s h,tilted_one β _ h,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg (kept_pos β s h a q).le,Real.norm_of_nonneg (kept_pos β _ h a q).le]
  exact mul_le_mul_of_nonneg_right ((one_le_div (kept_pos β s h a q)).mp
    (relative_kept β d h a q).1) (norm_nonneg _)

lemma centered_change (v : Tame O) :
    (tiltedMean β c t θ (s ∪ r) O - tiltedMean β c t θ s O) * tilted β c t θ (s ∪ r) 1 =
      ∫ U in hard N t, ((gain θ r U:ℂ) - ((kept β c t θ (s ∪ r) / kept β c t θ s:ℝ):ℂ)) *
        ((gain θ s U:ℂ) * ((wilsonWeight β c U:ℂ) * reading O U)) ∂gaugeMeasure (N*2) := by
  have z := tilted_ne β (s ∪ r) h a q
  have l : tilted β c t θ (s ∪ r) 1 / tilted β c t θ s 1 =
      ((kept β c t θ (s ∪ r) / kept β c t θ s:ℝ):ℂ) := by
    rw [tilted_one β _ h,tilted_one β _ h,mul_div_mul_right _ _ mass_ne,Complex.ofReal_div]
  rw [sub_mul,tiltedMean,div_mul_cancel₀ _ z,tiltedMean,div_mul_eq_mul_div, mul_comm (tilted β c t θ s O),
    ← div_mul_eq_mul_div,l,tilted,tilted,← integral_const_mul,
    ← integral_sub (tilted_finite β _ h v).integrableOn
      ((tilted_finite β _ h v).integrableOn.const_mul _)]
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  dsimp only
  rw [gain_union d,Complex.ofReal_mul,mul_assoc,sub_mul]

end Paper.FermionFiber
end

/-! ## Uniform control using the absolute mass at the initial face set -/
noncomputable section
namespace Paper.FermionFiber
open MeasureTheory Filter Matrix YM YM.CF YM.WilsonStartup
open scoped Topology Matrix.Norms.L2Operator ComplexOrder

open Finset
variable {N : ℕ+} (β : ℝ) {c : SU2 → ℝ} {t θ : ℝ} {s r : Finset (FineFace N)}
  {O : GaugeField (N*2) → Grassmann N} (h : IsCutoff c) (a : 0 < t) (q : 0 ≤ θ)
include h a q

theorem sparse_move (v : Tame O) (d : Disjoint s r) :
    ‖tiltedMean β c t θ (s ∪ r) O - tiltedMean β c t θ s O‖ ≤
      (Real.exp (θ * (r.card * (t^6/16))) - 1) * totalSource β c t θ s O := by
  rw [totalSource,← mul_div_assoc,le_div_iff₀ (norm_pos_iff.mpr (tilted_ne β s h a q))]
  refine (mul_le_mul_of_nonneg_left (divisor_grows β d h a q) (norm_nonneg _)).trans ?_
  rw [← norm_mul,centered_change β d h a q v,← integral_const_mul]
  apply norm_integral_le_of_norm_le ((tilted_finite β s h v).norm.integrableOn.const_mul _)
  filter_upwards [ae_restrict_mem (hard_closed N t).measurableSet] with U m
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (gain_centered β d h a q m) (norm_nonneg _)

theorem actionIncrement_bound (v : Tame O) {p : FineFace N} (j : p ∉ s) :
    ‖actionIncrement β c t θ O s p‖ ≤
      (Real.exp (θ * (t^6/16)) - 1) * totalSource β c t θ s O := by
  have d : Disjoint s ({p}:Finset (FineFace N)) := disjoint_singleton_right.mpr j
  rw [← actionIncrement_eq β s h a q v j]
  simpa only [union_singleton,card_singleton,Nat.cast_one,one_mul] using
    sparse_move β h a q v d

theorem sparse_from_hard (v : Tame O) (s : Finset (FineFace N)) :
    ‖tiltedMean β c t θ s O - restricted β c (hard N t) O‖ ≤
      (Real.exp (θ * (s.card * (t^6/16))) - 1) *
      ((∫ U in hard N t, absolute β c O U ∂gaugeMeasure (N*2)) /
        ‖undivided β c (hard N t) 1‖) := by
  simpa only [first_mean,empty_union,totalSource,gain_empty,Complex.ofReal_one,one_mul,
    no_face,absolute] using sparse_move β h a q v (show Disjoint ∅ s by simp)

end Paper.FermionFiber
end

/-! ## Depth dependent bound with a growing face set and a growing source -/
noncomputable section
namespace Paper.FermionFiber
open MeasureTheory Filter Matrix YM YM.CF YM.WilsonStartup
open scoped Topology Matrix.Norms.L2Operator ComplexOrder

open YM.Pressure

lemma exp_le_small {u M D : ℝ} (p : 0 ≤ u) (m : 0 ≤ M)
    (b : u * (1 + M) ≤ D) (q : D < 1/2) :
    (Real.exp u - 1) * M ≤ 2 * D := by
  have z : u < 1/2 := lt_of_le_of_lt (le_trans (le_mul_of_one_le_right p
    (le_add_of_nonneg_right m)) b) q
  have a := (le_div_iff₀ (by linarith : 0 < 1-u)).mp
    (Real.exp_bound_div_one_sub_of_interval p (by linarith))
  have c : Real.exp u ≤ 2 := by
    nlinarith [mul_nonneg (Real.exp_pos u).le (show 0 ≤ 1/2-u by linarith)]
  have e : Real.exp u - 1 ≤ 2*u := by nlinarith
  exact (mul_le_mul_of_nonneg_right e m).trans (by nlinarith)

lemma sparse_rate {δ B C : ℝ} (d : 0 < δ) (b : 0 ≤ B) (c : 0 ≤ C) :
    ∀ᶠ x : ℝ in atTop, ∀ θ k M : ℝ, 0 ≤ θ → θ ≤ B*x → 0 ≤ k → 0 ≤ M →
      k * (1 + M) ≤ C * x ^ (2-δ) →
      (Real.exp (θ * (k * (temp x ^ 6/16))) - 1) * M ≤
        2 * (B * C / 16 * x ^ (-(δ/2))) := by
  have e := (tendsto_rpow_neg_atTop (show 0 < δ/2 by positivity)).const_mul (B * C / 16)
  rw [mul_zero] at e
  filter_upwards [e.eventually_lt_const (by norm_num : (0:ℝ) < 1/2),
    Work.E09.temp_cost (δ/12) (by positivity),eventually_gt_atTop 0] with x a t p
  intro θ k M u l y m z
  refine exp_le_small (by positivity) m ?_ a
  have w := pow_le_pow_left₀ (Work.E09.temp_pos p).le t 6
  rw [← Real.rpow_mul_natCast p.le] at w
  calc
    _ = θ * (k * (1 + M)) * (temp x ^ 6) / 16 := by ring
    _ ≤ B*x * (C * x ^ (2-δ)) * x ^ ((-(1/2)+δ/12)*(6:ℕ)) / 16 :=
      div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul l z (by positivity) (by positivity))
        w (by positivity) (by positivity)) (by positivity)
    _ = B * C / 16 * (x^((1:ℝ) + (2-δ) + ((-(1/2)+δ/12)*(6:ℕ)))) := by
      rw [Real.rpow_add p,Real.rpow_add p,Real.rpow_one]
      ring
    _ = _ := by rw [show (1:ℝ) + (2-δ) + ((-(1/2)+δ/12)*(6:ℕ)) = -(δ/2) by push_cast; ring]

end Paper.FermionFiber
end

/-! ## Sparse corrections vanish even after arbitrary disjoint corrections -/
noncomputable section
namespace Paper.FermionFiber
open MeasureTheory Filter Matrix YM YM.CF YM.WilsonStartup
open scoped Topology Matrix.Norms.L2Operator ComplexOrder

open YM.Pressure
variable {ι : Type*} {l : Filter ι} {N : ι → ℕ+} {c : SU2 → ℝ} {x β θ : ι → ℝ}
  {O : ∀ i, GaugeField (N i*2) → Grassmann (N i)}
  (s r : ∀ i, Finset (FineFace (N i)))

theorem sparse_limit (h : IsCutoff c) (g : Tendsto x l atTop)
    {δ B C : ℝ} (d : 0 < δ) (b : 0 ≤ B) (u : 0 ≤ C)
    (w : ∀ᶠ i in l, 0 ≤ θ i ∧ θ i ≤ B*x i)
    (v : ∀ᶠ i in l, Tame (O i)) (e : ∀ᶠ i in l, Disjoint (s i) (r i))
    (z : ∀ᶠ i in l, ((r i).card:ℝ) *
      (1 + totalSource (β i) c (temp (x i)) (θ i) (s i) (O i)) ≤ C * x i ^ (2-δ)) :
    Tendsto (fun i => tiltedMean (β i) c (temp (x i)) (θ i) (s i ∪ r i) (O i) -
      tiltedMean (β i) c (temp (x i)) (θ i) (s i) (O i)) l (𝓝 0) := by
  have k := (((tendsto_rpow_neg_atTop (show 0 < δ/2 by positivity)).comp g).const_mul
    (B * C / 16)).const_mul 2
  simp only [Function.comp_def,mul_zero] at k
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ k
  filter_upwards [g.eventually (sparse_rate d b u),g.eventually_gt_atTop 0,w,v,e,z]
    with i j p a y m n
  refine (sparse_move _ h (Work.E09.temp_pos p) a.1 y m).trans
    (j _ _ _ a.1 a.2 (by positivity) ?_ n)
  exact div_nonneg (integral_nonneg fun _ => norm_nonneg _) (norm_nonneg _)

end Paper.FermionFiber
end

/-! ## A uniform estimate over measurable gauge observables including events -/
noncomputable section
namespace Paper.FermionFiber
open MeasureTheory Filter Matrix YM YM.CF YM.WilsonStartup
open scoped Topology Matrix.Norms.L2Operator ComplexOrder

open Finset
variable {N : ℕ+} (β : ℝ) {c : SU2 → ℝ} {t θ : ℝ}
  (h : IsCutoff c) (a : 0 < t) (q : 0 ≤ θ)
  {f : GaugeField (N*2) → ℂ}

include h in
lemma source_one (s : Finset (FineFace N)) (U : GaugeField (N*2)) :
    ‖(gain θ s U:ℂ) * ((wilsonWeight β c U:ℂ) * reading 1 U)‖ =
      gain θ s U * vacuum N β c U * ‖massIntegral N‖ := by
  change ‖(gain θ s U:ℂ) * (_ * berezin (_ * 1))‖ = _
  rw [test_eval h β,← mul_assoc,← Complex.ofReal_mul,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg (by unfold gain; positivity) (vacuum_nonneg h β U))]

include h a q

theorem total_gauge (s : Finset (FineFace N)) (m : Measurable f)
    {K : ℝ} (p : ∀ U, ‖f U‖ ≤ K) :
    totalSource β c t θ s (fun U => f U • 1) ≤ K := by
  have v := Tame.smul m ⟨K,p⟩ (tame_const (1 : Grassmann N))
  rw [totalSource,div_le_iff₀ (norm_pos_iff.mpr (tilted_ne β s h a q)),tilted_one β s h,
    norm_mul,Complex.norm_real,Real.norm_of_nonneg (kept_pos β s h a q).le,kept,
    ← integral_mul_const,← integral_const_mul]
  have i := weighted_finite (gain_ct θ s) (vacuum_sum (N:=N) h β).1
  refine integral_mono (tilted_finite β s h v).norm.integrableOn
    ((i.integrableOn.mul_const _).const_mul _) fun U => ?_
  simp only [reading,map_smul,smul_eq_mul]
  rw [mul_left_comm (wilsonWeight β c U:ℂ),mul_left_comm (gain θ s U:ℂ),norm_mul,
    ← source_one β h s U]
  exact mul_le_mul_of_nonneg_right (p U) (norm_nonneg _)

theorem gauge_change {s r : Finset (FineFace N)} (d : Disjoint s r)
    (m : Measurable f) {K : ℝ} (p : ∀ U, ‖f U‖ ≤ K) :
    ‖tiltedMean β c t θ (s ∪ r) (fun U => f U • 1) -
      tiltedMean β c t θ s (fun U => f U • 1)‖ ≤
        (Real.exp (θ * (r.card * (t^6/16))) - 1) * K := by
  refine (sparse_move β h a q (Tame.smul m ⟨K,p⟩ (tame_const (1:Grassmann N))) d).trans ?_
  exact mul_le_mul_of_nonneg_left (total_gauge β h a q s m p)
    (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by positivity)))

end Paper.FermionFiber
end

/-! ## Uniform comparison over all measurable gauge tests at the prescribed threshold -/
noncomputable section
namespace Paper.FermionFiber
open MeasureTheory Filter Matrix YM YM.CF YM.WilsonStartup
open scoped Topology Matrix.Norms.L2Operator ComplexOrder

open YM.Pressure
variable {ι : Type*} {l : Filter ι} {N : ι → ℕ+} {c : SU2 → ℝ} {x β θ : ι → ℝ}
  (s r : ∀ i, Finset (FineFace (N i)))

/-- The background can include every other face. The test and the
corrected faces may both depend on the cutoff. -/
theorem gauge_uniform (β : ι → ℝ) (h : IsCutoff c) (g : Tendsto x l atTop)
    {δ B C : ℝ} (d : 0 < δ) (b : 0 ≤ B) (u : 0 ≤ C)
    (w : ∀ᶠ i in l, 0 ≤ θ i ∧ θ i ≤ B*x i)
    (e : ∀ᶠ i in l, Disjoint (s i) (r i))
    (z : ∀ᶠ i in l, ((r i).card:ℝ) ≤ C * x i ^ (2-δ)) :
    ∀ᶠ i in l, ∀ f : GaugeField (N i*2) → ℂ, Measurable f → (∀ U, ‖f U‖ ≤ 1) →
      ‖tiltedMean (β i) c (temp (x i)) (θ i) (s i ∪ r i) (fun U => f U • 1) -
        tiltedMean (β i) c (temp (x i)) (θ i) (s i) (fun U => f U • 1)‖ ≤
      2 * (B * (2*C) / 16 * x i ^ (-(δ/2))) := by
  filter_upwards [g.eventually (sparse_rate d b (show 0 ≤ 2*C by positivity)),
    g.eventually_gt_atTop 0,w,e,z] with i j p a y m
  intro f v k
  refine (gauge_change _ h (Work.E09.temp_pos p) a.1 y v k).trans
    (j _ _ 1 a.1 a.2 (by positivity) one_pos.le ?_)
  linarith only [m]

end Paper.FermionFiber
end
