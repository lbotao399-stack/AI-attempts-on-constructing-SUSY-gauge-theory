import Cutoff.Action
import Cutoff.Exclusion
import Cutoff.Sources
import YM.Work.E09.Scales

/-! # A bounded-cost rotation inside the hard event -/
noncomputable section
namespace Paper.FermionFiber
open MeasureTheory Filter Matrix YM YM.CF YM.WilsonStartup
open scoped Topology Matrix.Norms.L2Operator ComplexOrder

variable {N : ℕ+} {r t β : ℝ} {g : SU2} {c : SU2 → ℝ}

lemma small_rotation :
    ∃ d : ℝ, 0 < d ∧ ∀ r, 0 < r → r ≤ d → ∃ g : SU2, size g = 3*r := by
  obtain ⟨s,p,q⟩ := exists_between Real.pi_pos
  have h := arc_size_pos p q
  refine ⟨size (arc 0 s)/3,by positivity,?_⟩
  intro r a b
  have k : 3*r ∈ Set.Icc (size (arc 0 0)) (size (arc 0 s)) := by
    rw [arc_zero,show size 1 = 0 by simp [size]]
    exact ⟨by positivity,by linarith⟩
  obtain ⟨u,_,v⟩ := intermediate_value_Icc p.le arc_size.continuousOn k
  exact ⟨arc 0 u,v⟩

lemma hard_kick (e : size g = 3*r) (w : 4*r ≤ t) {x : Lattice N} {U : GaugeField (N*2)}
    (s : U ∈ stars {x} r) (m : U ∈ hard N t) : kick x g * U ∈ hard N t := by
  apply (hard_iff ..).mpr
  intro z i j a
  by_cases l : (z,i,j) ∈ incident x
  · have v := s x (Finset.mem_singleton_self _) z i j a l
    exact (changed x g U z a l).trans (by linarith)
  rw [away _ _ _ _ a l]
  exact (hard_iff ..).mp m _ _ _ a

lemma hard_factor (h : ∀ u, size u ≤ t → c u = 1)
    (p : 0 ≤ r) (w : 4*r ≤ t) (e : size g = 3*r)
    (l : 0 ≤ β) (k : β/2 * (4*r)^2 ≤ 1) (U V : SU2)
    (a : size U ≤ r) (b : size V ≤ r + size g) :
    Real.exp (-1) * factor β c U ≤ factor β c V := by
  rw [factor,factor,h U (by linarith),h V (by linarith),mul_one,mul_one,←Real.exp_add]
  apply Real.exp_le_exp.mpr
  have z : (trace U.val).re - (trace V.val).re ≤ (4*r)^2 := by
    linarith [size_square U,size_square V,sq_nonneg (size U),
      pow_le_pow_left₀ (show 0 ≤ size V from norm_nonneg _) (by linarith : size V ≤ 4*r) 2]
  linarith [mul_le_mul_of_nonneg_left z (show 0 ≤ β/2 by positivity)]

lemma hard_vacuum_kick (b : IsCutoff c) (h : ∀ u, size u ≤ t → c u = 1)
    (p : 0 ≤ r) (w : 4*r ≤ t) (e : size g = 3*r)
    (l : 0 ≤ β) (k : β/2 * (4*r)^2 ≤ 1)
    {x : Lattice N} {U : GaugeField (N*2)} (s : U ∈ stars {x} r) :
    Real.exp (-1)^8 * (hard N t).indicator (vacuum N β c) U ≤
      (hard N t).indicator (vacuum N β c) (kick x g * U) := by
  by_cases m : U ∈ hard N t ∧ wilsonWeight β c U ≠ 0
  · rw [Set.indicator_of_mem m.1,Set.indicator_of_mem (hard_kick e w s m.1),
      vacuum,vacuum,links_fixed,←mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (wilson_cost b (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by norm_num))
        (hard_factor h p w e l k) (s:=∅) s)
      (Complex.le_def.mp (gluino_nonneg _ _ ((wilsonFamily N β b).regular _ m.2))).1
  have z : (hard N t).indicator (vacuum N β c) U = 0 := by
    by_cases y : U ∈ hard N t
    · rw [Set.indicator_of_mem y,vacuum,not_not.mp (fun d => m ⟨y,d⟩),zero_mul]
    exact Set.indicator_of_notMem y _
  rw [z,mul_zero]
  exact Set.indicator_nonneg (fun _ _ => vacuum_nonneg b β _) _

end Paper.FermionFiber
end

/-! ## A positive fraction of the restricted mass has a resolvable plaquette at each star -/
noncomputable section
namespace Paper.FermionFiber
open MeasureTheory Filter Matrix YM YM.CF YM.WilsonStartup
open scoped Topology Matrix.Norms.L2Operator ComplexOrder

open Finset
variable {N : ℕ+} {r t β : ℝ} {g : SU2} {c : SU2 → ℝ}

lemma star_floor (b : IsCutoff c) (h : ∀ u, size u ≤ t → c u = 1)
    (p : 0 < r) (w : 4*r ≤ t) (e : size g = 3*r)
    (l : 0 ≤ β) (k : β/2 * (4*r)^2 ≤ 1) (x : Lattice N) :
    let f := (hard N t).indicator (vacuum N β c)
    Real.exp (-1)^8 / 2 * (∫ U, f U ∂gaugeMeasure (N*2)) ≤
      ∫ U, (stars {x} r)ᶜ.indicator f U ∂gaugeMeasure (N*2) := by
  intro f
  have i : Integrable f (gaugeMeasure (N*2)) :=
    (vacuum_sum b β).1.indicator (hard_closed ..).measurableSet
  have n : ∀ U, 0 ≤ f U := Set.indicator_nonneg (fun _ _ => vacuum_nonneg b β _)
  have a := release_one (w:=Real.exp (-1)^8) (r:=r) (g:=g) id continuous_id (fun _ _ => rfl)
    i n (by linarith) x ∅ (notMem_empty _) (fun _ v => hard_vacuum_kick b h p.le w e l k v)
  have z : stars (N:=N) ∅ r = Set.univ := by ext; simp [stars]
  simp only [Set.preimage_id,z,Measure.restrict_univ,insert_empty_eq] at a
  have u := (stars_closed ({x} : Finset (Lattice N)) r).measurableSet
  have d := integral_add_compl u i
  rw [integral_indicator u.compl]
  have y : Real.exp (-1)^8 ≤ 1 :=
    pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by norm_num))
  have v : 0 ≤ ∫ U in (stars {x} r)ᶜ, f U ∂gaugeMeasure (N*2) := integral_nonneg n
  rw [←d]
  rw [←d] at a
  linarith only [a,mul_le_mul_of_nonneg_right y v]

lemma total_charge (f : GaugeField (N*2) → ℝ) (q : ∀ U, 0 ≤ f U) (p : 0 ≤ r)
    (U : GaugeField (N*2)) :
    (∑ x : Lattice N, r^6 / 32 * (stars {x} r)ᶜ.indicator f U) ≤ correction U * f U := by
  let d (z : FineFace N) := WilsonStartup.residual SU.group (n:=N*2) z (fun e => toE (U e))
  have a (z) : 0 ≤ d z := le_trans (by positivity) (surplus_bounds _).1
  have w : (∑ x, ∑ z ∈ starFaces x, d z) ≤ correction U := by
    rw [←sum_biUnion (separate_stars univ)]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => a _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right w (q U))
  rw [sum_mul]
  apply sum_le_sum
  intro x _
  by_cases b : U ∈ (stars {x} r)ᶜ
  · rw [Set.indicator_of_mem b]
    exact mul_le_mul_of_nonneg_right (star_charge p b) (q U)
  rw [Set.indicator_of_notMem b,mul_zero]
  exact mul_nonneg (sum_nonneg (fun _ _ => a _)) (q U)

end Paper.FermionFiber
end

/-! ## A lower bound for the mean correction under the hard restriction -/
noncomputable section
namespace Paper.FermionFiber
open MeasureTheory Filter Matrix YM YM.CF YM.WilsonStartup
open scoped Topology Matrix.Norms.L2Operator ComplexOrder

open Finset
variable {N : ℕ+} {r t β : ℝ} {g : SU2} {c : SU2 → ℝ}

lemma weighted_finite {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [CompactSpace X]
    [OpensMeasurableSpace X] {K : Type*} [RCLike K] {μ : Measure X} {f j : X → K}
    (s : Continuous j) (i : Integrable f μ) : Integrable (fun x => j x * f x) μ := by
  obtain ⟨C,b⟩ := isCompact_univ.exists_bound_of_continuousOn s.continuousOn
  exact i.bdd_mul s.aestronglyMeasurable (.of_forall fun x => b x (Set.mem_univ x))

theorem correction_mean (b : IsCutoff c) (h : ∀ u, size u ≤ t → c u = 1)
    (p : 0 < r) (w : 4*r ≤ t) (e : size g = 3*r)
    (l : 0 ≤ β) (k : β/2 * (4*r)^2 ≤ 1) :
    (N.val:ℝ)^4 * (r^6 / 32 * (Real.exp (-1)^8 / 2)) *
      (∫ U in hard N t, vacuum N β c U ∂gaugeMeasure (N*2)) ≤
      ∫ U in hard N t, correction U * vacuum N β c U ∂gaugeMeasure (N*2) := by
  let f := (hard N t).indicator (vacuum N β c)
  let v := gaugeMeasure (N*2)
  let m := (hard_closed N t).measurableSet
  let a := fun (x : Lattice N) (U : GaugeField (N*2)) => r^6 / 32 * (stars {x} r)ᶜ.indicator f U
  have i : Integrable f v := (vacuum_sum b β).1.indicator m
  have j (x) (_ : x ∈ univ) : Integrable (a x) v :=
    (i.indicator (stars_closed _ _).measurableSet.compl).const_mul _
  have y : ∀ U, 0 ≤ f U := Set.indicator_nonneg (fun _ _ => vacuum_nonneg b β _)
  have q : (∫ U, ∑ x, a x U ∂v) ≤ ∫ U, correction U * f U ∂v :=
    integral_mono_of_nonneg (.of_forall fun U => sum_nonneg fun x _ =>
      mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ => y _) U))
      (weighted_finite correction_ct i) (.of_forall (total_charge f y p.le))
  rw [integral_finsetSum _ j] at q
  rw [←integral_indicator m,←integral_indicator m]
  simp only [Set.indicator_mul_right]
  apply le_trans _ q
  have d : Fintype.card (Lattice N) = N.val ^ 4 := by simp [Lattice,ZMod.card]
  calc
    _ = ∑ _x : Lattice N, r^6 / 32 * (Real.exp (-1)^8 / 2 * ∫ U, f U ∂v) := by
      rw [sum_const,card_univ,d,nsmul_eq_mul,Nat.cast_pow]
      dsimp only [f,v]
      ring
    _ ≤ _ := by
      refine sum_le_sum fun x _ => ?_
      unfold a
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (star_floor b h p w e l k x) (by positivity)

end Paper.FermionFiber
end

/-! ## Two-sided bounds for changing only the hard gauge action -/
noncomputable section
namespace Paper.FermionFiber
open MeasureTheory Filter Matrix YM YM.CF YM.WilsonStartup
open scoped Topology Matrix.Norms.L2Operator ComplexOrder

variable {N : ℕ+} {r t β : ℝ} {g : SU2} {c : SU2 → ℝ}

lemma exp_mean {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [CompactSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} {f d : X → ℝ} {m : ℝ}
    (a : Continuous d) (i : Integrable f μ) (p : ∀ x, 0 ≤ f x)
    (e : m * (∫ x, f x ∂μ) ≤ ∫ x, d x * f x ∂μ) :
    Real.exp m * (∫ x, f x ∂μ) ≤ ∫ x, Real.exp (d x) * f x ∂μ := by
  have l := (weighted_finite a i).sub (i.const_mul m)
  have k := integral_mono ((l.add i).const_mul (Real.exp m))
    (weighted_finite a.rexp i) (fun x => by
      change Real.exp m * (d x * f x - m * f x + f x) ≤ _
      rw [← sub_mul,←add_one_mul,←mul_assoc]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left (Real.add_one_le_exp (d x - m)) (Real.exp_pos m).le).trans_eq
          (by rw [← Real.exp_add, add_sub_cancel])) (p x))
  change (∫ x, Real.exp m * ((d x * f x - m * f x) + f x) ∂μ) ≤ _ at k
  have l' : Integrable (fun x => d x * f x - m * f x) μ := l
  rw [integral_const_mul,integral_add l' i,
    integral_sub (weighted_finite a i) (i.const_mul m),integral_const_mul] at k
  exact le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sub_nonneg.mpr e))
    (Real.exp_pos _).le) k

/-- Both integrals use the same oriented massless overlap vacuum on
the same hard event. Only the face action changes. -/
def ratio (N : ℕ+) (β : ℝ) (c : SU2 → ℝ) (t θ : ℝ) : ℝ :=
  (∫ U in hard N t, Real.exp (θ * correction U) * vacuum N β c U ∂gaugeMeasure (N*2)) /
    ∫ U in hard N t, vacuum N β c U ∂gaugeMeasure (N*2)

theorem ratio_upper (b : IsCutoff c) (p : 0 < t) {θ : ℝ} (q : 0 ≤ θ) :
    ratio N β c t θ ≤ Real.exp (θ * (((N*2:ℕ+).val^4 * 6:ℕ) * (t^6/16:ℝ))) := by
  have i := (vacuum_sum (N:=N) b β).1
  have m := (hard_closed N t).measurableSet
  rw [ratio,div_le_iff₀ (retained_pos b β m (hard_free p)),← integral_const_mul]
  exact integral_mono_ae
    (weighted_finite (continuous_const.mul correction_ct).rexp i.integrableOn)
    (i.integrableOn.const_mul _) ((ae_restrict_mem m).mono fun U a =>
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (correction_le a) q)) (vacuum_nonneg b β U))

theorem ratio_lower (b : IsCutoff c) (h : ∀ u, size u ≤ t → c u = 1)
    (p : 0 < r) (w : 4*r ≤ t) (e : size g = 3*r)
    (l : 0 ≤ β) (k : β/2 * (4*r)^2 ≤ 1) {θ : ℝ} (q : 0 ≤ θ) :
    Real.exp (θ * ((N.val:ℝ)^4 * (r^6 / 32 * (Real.exp (-1)^8 / 2)))) ≤
      ratio N β c t θ := by
  have m := (hard_closed N t).measurableSet
  rw [ratio,le_div_iff₀ (retained_pos b β m (hard_free (by linarith)))]
  apply exp_mean (continuous_const.mul correction_ct) (vacuum_sum b β).1.integrableOn
    (vacuum_nonneg b β)
  simp only [Pi.mul_apply,mul_assoc,integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ q
  simpa only [mul_assoc] using correction_mean (N:=N) b h p w e l k

end Paper.FermionFiber
end

/-! ## Pressure cost at the prescribed fine cutoff -/
noncomputable section
namespace Paper.FermionFiber
open MeasureTheory Filter Matrix YM YM.CF YM.WilsonStartup
open scoped Topology Matrix.Norms.L2Operator ComplexOrder

open YM.Pressure

lemma sixth_cost :
    ∀ᶠ x : ℝ in atTop, temp x ^ 6 ≤ 1/x^2 := by
  filter_upwards [Work.E09.temp_cost (1/6) (by norm_num),eventually_gt_atTop 0] with x b p
  refine (pow_le_pow_left₀ (Work.E09.temp_pos p).le b 6).trans_eq ?_
  rw [← Real.rpow_mul_natCast p.le,show (-(1/2:ℝ)+1/6)*(6:ℕ) = -(2:ℕ) by norm_num,
    Real.rpow_neg p.le,Real.rpow_natCast,one_div]

lemma sixth_small {x β : ℝ} (p : 0 < x) (b : β ≤ 2*x) :
    β/2 * (4*((Real.sqrt x)⁻¹/4))^2 ≤ 1 ∧ 4*((Real.sqrt x)⁻¹/4) ≤ temp x := by
  rw [mul_div_cancel₀ _ (by norm_num : (4:ℝ)≠0)]
  constructor
  · rw [inv_pow,Real.sq_sqrt p.le,←div_eq_mul_inv,div_le_iff₀ p]
    linarith
  exact le_mul_of_one_le_right (by positivity) (Real.one_le_exp_iff.mpr (sq_nonneg _))

/-- The two estimates use the numbers of gluino sites and of fine
plaquettes respectively. The latter is 96 times the former. -/
theorem pressure_window {c : SU2 → ℝ} (h : IsCutoff c) {d : ℝ} (e : 0 < d)
    (v : ∀ u, size u ≤ d → c u = 1) :
    ∀ᶠ x : ℝ in atTop, ∀ β, x/2 ≤ β → β ≤ 2*x → ∀ B : ℝ, 0 ≤ B → ∀ N : ℕ+,
      Real.exp ((N.val:ℝ)^4 * (B * Real.exp (-1)^8 / 524288 / x^2)) ≤
        ratio N β c (temp x) (β*B) ∧
      ratio N β c (temp x) (β*B) ≤ Real.exp ((N.val:ℝ)^4 * (12*B/x)) := by
  obtain ⟨a,q,j⟩ := small_rotation
  have y : Tendsto temp atTop (𝓝 0) := by simpa using Work.E09.radiusB_temp 0
  have z := (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).div_const 4
  rw [zero_div] at z
  filter_upwards [eventually_gt_atTop 0,y.eventually_le_const e,z.eventually_le_const q,
    sixth_cost] with x p w f m
  intro β l b B u N
  have t : 0 < β := lt_of_lt_of_le (by positivity) l
  have t' := Work.E09.temp_pos p
  have r : 0 < (Real.sqrt x)⁻¹/4 := by positivity
  obtain ⟨g,G⟩ := j _ r f
  have H := sixth_small p b
  constructor
  · apply le_trans _ (ratio_lower (N:=N) h (fun U k => v U (k.trans w)) r H.2 G t.le H.1
      (mul_nonneg t.le u))
    apply Real.exp_le_exp.mpr
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right l u) (by positivity))
    apply le_of_eq
    rw [div_pow,inv_pow,show (Real.sqrt x)^6 = ((Real.sqrt x)^2)^3 by ring,Real.sq_sqrt p.le]
    field_simp
    ring
  refine (ratio_upper (N:=N) h t' (mul_nonneg t.le u)).trans (Real.exp_le_exp.mpr ?_)
  have H' := mul_le_mul (mul_le_mul_of_nonneg_right b u)
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right m (by norm_num : (0:ℝ) ≤ 16))
      (show 0 ≤ (((N*2:ℕ+).val^4 * 6:ℕ):ℝ) by positivity)) (by positivity) (by positivity)
  refine H'.trans_eq ?_
  simp only [PNat.mul_coe,PNat.val_ofNat]
  push_cast
  field_simp
  ring

end Paper.FermionFiber
end

/-! ## The pressure difference vanishes although the hard partition ratio diverges -/
noncomputable section
namespace Paper.FermionFiber
open MeasureTheory Filter Matrix YM YM.CF YM.WilsonStartup
open scoped Topology Matrix.Norms.L2Operator ComplexOrder

open YM.Pressure

theorem pressure_limit {ι : Type*} {l : Filter ι}
    {x β : ι → ℝ} {N : ι → ℕ+} {c : SU2 → ℝ} (h : IsCutoff c)
    {d : ℝ} (e : 0 < d) (v : ∀ u, size u ≤ d → c u = 1)
    (g : Tendsto x l atTop) (w : ∀ᶠ i in l, x i/2 ≤ β i ∧ β i ≤ 2*x i)
    {B : ℝ} (p : 0 ≤ B) :
    Tendsto (fun i => Real.log (ratio (N i) (β i) c (temp (x i)) (β i*B)) /
      ((N i).val:ℝ)^4) l (𝓝 0) := by
  have b := g.eventually (pressure_window h e v)
  refine squeeze_zero' ?_ ?_ (g.const_div_atTop (12*B))
  · filter_upwards [b,w,g.eventually_gt_atTop 0] with i j a y
    apply div_nonneg _ (by positivity)
    exact Real.log_nonneg ((Real.one_le_exp_iff.mpr (by positivity)).trans
      (j _ a.1 a.2 _ p (N i)).1)
  filter_upwards [b,w] with i j a
  obtain ⟨u,q⟩ := j _ a.1 a.2 _ p (N i)
  have z := Real.log_le_log ((Real.exp_pos _).trans_le u) q
  rw [Real.log_exp] at z
  rw [div_le_iff₀ (by positivity),mul_comm (12*B/x i)]
  exact z

theorem ratio_infinite {ι : Type*} {l : Filter ι}
    {x β : ι → ℝ} {N : ι → ℕ+} {c : SU2 → ℝ} (h : IsCutoff c)
    {d : ℝ} (e : 0 < d) (v : ∀ u, size u ≤ d → c u = 1)
    (g : Tendsto x l atTop) (w : ∀ᶠ i in l, x i/2 ≤ β i ∧ β i ≤ 2*x i)
    {C : ℝ} (a : 0 < C) (n : ∀ᶠ i in l, x i ≤ C * (N i).val)
    {B : ℝ} (p : 0 < B) :
    Tendsto (fun i => ratio (N i) (β i) c (temp (x i)) (β i*B)) l atTop := by
  let k := B * Real.exp (-1)^8 / 524288
  have z : 0 < k := by unfold k; positivity
  have u : Tendsto (fun i => (x i)^2 * (k / C^4)) l atTop :=
    Tendsto.atTop_mul_const (by positivity) ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp g)
  refine tendsto_atTop_mono' l ?_ (Real.tendsto_exp_atTop.comp u)
  filter_upwards [g.eventually (pressure_window h e v),w,n,g.eventually_gt_atTop 0]
    with i j b m y
  refine le_trans (Real.exp_le_exp.mpr ?_) (j _ b.1 b.2 _ p.le (N i)).1
  change x i ^ 2 * (k / C^4) ≤ ((N i).val:ℝ)^4 * (k / x i^2)
  rw [←mul_div_assoc (x i ^ 2) k,←mul_div_assoc (((N i).val:ℝ)^4) k,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ y.le m 4) z.le]

end Paper.FermionFiber
end

/-! ## Consequences of the interval for the Step 13 inverse coupling -/
noncomputable section
namespace Paper.FermionFiber
open MeasureTheory Filter Matrix YM YM.CF YM.WilsonStartup
open scoped Topology Matrix.Norms.L2Operator ComplexOrder

open YM.Pressure

/-- Fixed data and a possibly changing period. The coefficient here is
the fraction of the startup action multiplying the correction. -/
theorem action_at_depth {c : SU2 → ℝ} (h : IsCutoff c)
    {d : ℝ} (e : 0 < d) (v : ∀ u, size u ≤ d → c u = 1)
    {N : ℕ → ℕ+} {x b : ℝ} {L : ℕ} {α : ℕ → ℝ}
    (a : 1 < L) (g : 0 < b) (n : ∀ k, L^k ≤ (N k).val)
    (w : ∀ k, (x + k*b)/8 ≤ α k ∧ α k ≤ (x + k*b)/2)
    (A : RG.Clip) (u : A.direct ≤ 1) :
    let R := fun k : ℕ => ratio (N k) (4*α k) c (temp (x + k*b)) (4*α k * Design.bulk A)
    Tendsto (fun k => Real.log (R k) / ((N k).val:ℝ)^4) atTop (𝓝 0) ∧
      (A.direct < 1 → Tendsto R atTop atTop) ∧
      (A.direct = 1 → ∀ᶠ k in atTop, R k = 1) := by
  intro R
  have m := hat_large (x:=x) g
  have j : ∀ᶠ k : ℕ in atTop, (x + k*b)/2 ≤ 4 * α k ∧ 4 * α k ≤ 2*(x + k*b) :=
    .of_forall fun k => by constructor <;> linarith [(w k).1,(w k).2]
  refine ⟨pressure_limit h e v m j (sub_nonneg.mpr u),fun p => ?_,fun p => ?_⟩
  · obtain ⟨z,f⟩ := log_window a g n w
    refine ratio_infinite h e v m j (mul_pos (by norm_num : (0:ℝ)<2) z) ?_
      (sub_pos.mpr p)
    filter_upwards [f] with k q
    have y := Real.log_le_self (show 0 ≤ ((N k).val:ℝ) by positivity)
    linarith [q.2,mul_le_mul_of_nonneg_left y z.le,(w k).1]
  filter_upwards [m.eventually_gt_atTop 0] with k q
  have z := retained_pos h (4*α k) (hard_closed (N k) (temp (x + k*b))).measurableSet
    (hard_free (Work.E09.temp_pos q))
  simp only [R,ratio,Design.bulk,p,sub_self,mul_zero,zero_mul,Real.exp_zero,one_mul]
  exact div_self z.ne'

end Paper.FermionFiber
end
