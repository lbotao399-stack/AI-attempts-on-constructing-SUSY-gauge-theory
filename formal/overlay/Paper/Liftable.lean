import Paper.ReadWeights
import Paper.VisibleCost

/-! # A test on the source data separates the smooth and sharp laws -/

namespace Paper.Readings
open Matrix MeasureTheory Filter
open scoped Matrix.Norms.L2Operator Topology ComplexOrder
attribute [local instance] YM.CF.opCStarAlgebra
noncomputable section
variable {N : ℕ+}

open Occupied

/-- A test on the ten readings. It asks whether some fine field with
these data satisfies the sharp plaquette constraint. -/
def liftable (N : ℕ+) (t : ℝ) : Set (GaugeField (N*2)) :=
  read ⁻¹' (read '' hardSet (N*2) t)

theorem liftable_closed (N : ℕ+) (t : ℝ) : IsClosed (liftable N t) :=
  ((hard_closed (N*2) t).isCompact.image read_continuous).isClosed.preimage read_continuous

theorem liftable_links {t : ℝ} {U : GaugeField (N*2)} (h : U ∈ liftable N t) :
    fermionLinks U ∈ fermionLinks '' hardSet (N*2) t := by
  obtain ⟨W,m,e⟩ := h
  exact ⟨W,m,same_links e⟩

theorem liftable_visible {t d : ℝ} (p : t ≤ d) : liftable N t ⊆ visibleSet N d := by
  intro U h
  obtain ⟨W,m,e⟩ := h
  refine visibleSet_mem.mpr fun x => ?_
  rw [← same_face e]
  exact ((hard_condition W t).mp m (fineSite x) 0 1 (by decide)).trans p

theorem inserted_integrable {f : GaugeField (N*2) → ℝ}
    (h : Integrable f (gaugeMeasure (N*2))) :
    Integrable (fun V => ∫ U, f (Retained.insert V U) ∂gaugeMeasure (N*2)) (gaugeMeasure N) :=
  ((Retained.law.integrable_comp h.aestronglyMeasurable).mpr h).integral_prod_left

/-- At fixed transport the absolute vacuum factor is constant. It may
vanish. The Wilson factor already discards inadmissible backgrounds. -/
theorem vacuum_insert {c : SU2 → ℝ} (hc : IsCutoff c) (β : ℝ) (V : GaugeField N)
    (U : GaugeField (N*2)) :
    vacuumDensity β c (Retained.insert V U) =
      wilsonWeight β c (Retained.insert V U) * |(gluinoIntegral (opposite N) V 0 0).re| := by
  unfold vacuumDensity
  by_cases k : wilsonWeight β c (Retained.insert V U) = 0
  · simp [k]
  have z := (Complex.le_def.mp (gluino_nonneg (opposite N) _
    ((wilsonFamily N β hc).regular _ k))).1
  rw [Retained.section_links] at z ⊢
  rw [abs_of_nonneg z]

/-- Transfer any uniform bound on the conditional gauge integrals to the
normalized vacuum, restricting the transport to the sharp image. -/
theorem vacuum_lift {c : SU2 → ℝ} (hc : IsCutoff c) (β : ℝ)
    {d t q : ℝ} (p : t ≤ d) (u : 0 ≤ q)
    (b : ∀ V ∈ fermionLinks '' hardSet (N*2) t,
      let W := fun U => wilsonWeight β c (Retained.insert V U)
      (∫ U, (visibleSet N d).indicator (fun _ => (1:ℝ)) (Retained.insert V U) * W U
         ∂gaugeMeasure (N*2)) ≤ q * ∫ U, W U ∂gaugeMeasure (N*2)) :
    ‖expectation β c ((liftable N t).indicator (fun _ => (1 : Grassmann N)))‖ ≤ q := by
  obtain ⟨i,z⟩ := vacuum_mass N β hc
  have m := (liftable_closed N t).measurableSet
  have n := setIntegral_nonneg (μ:=gaugeMeasure (N*2)) m (fun U _ => vacuum_nonneg β hc U)
  rw [vacuum_event β hc m,Complex.norm_of_nonneg (div_nonneg n z.le),
    div_le_iff₀ z,← integral_indicator m,Retained.disintegrate (i.indicator m),Retained.disintegrate i,
    ← integral_const_mul]
  refine integral_mono (inserted_integrable (i.indicator m)) ((inserted_integrable i).const_mul q) ?_
  intro V
  dsimp only
  by_cases h : V ∈ fermionLinks '' hardSet (N*2) t
  · let I := Retained.insert V
    let W := fun U => wilsonWeight β c (I U)
    let A := |(gluinoIntegral (opposite N) V 0 0).re|
    have mI : Measurable I :=
      (Retained.insert_continuous.comp (continuous_const.prodMk continuous_id)).measurable
    have s := mI (liftable_closed N t).measurableSet
    have r := mI (visibleSet_closed N d).measurableSet
    have j : Continuous W := (wilsonFamily N β hc).continuous.comp
      (Retained.insert_continuous.comp (continuous_const.prodMk continuous_id))
    have k := (j.integrable_of_hasCompactSupport (μ:=gaugeMeasure (N*2))
      (HasCompactSupport.of_compactSpace _)).mul_const A
    have e (S : Set (GaugeField (N*2))) (U : GaugeField (N*2)) :
        S.indicator (vacuumDensity β c) (Retained.insert V U) =
          (I ⁻¹' S).indicator (fun Y => W Y * A) U := by
      classical
      simp only [Set.indicator_apply,Set.mem_preimage, show I = Retained.insert V by rfl]
      split
      · exact vacuum_insert hc β V U
      rfl
    simp_rw [e]
    refine le_trans (integral_mono (k.indicator s) (k.indicator r)
      (Set.indicator_le_indicator_of_subset (Set.preimage_mono (liftable_visible p))
        (fun U => mul_nonneg (Wilson.nonnegative hc.nonneg _ _) (abs_nonneg _)))) ?_
    have a (U) : (I ⁻¹' visibleSet N d).indicator (fun Y => W Y * A) U =
        ((visibleSet N d).indicator (fun _ => (1:ℝ)) (I U) * W U) * A := by
      classical
      simp only [Set.indicator_apply,Set.mem_preimage, show I = Retained.insert V by rfl]
      split <;> simp
    simp_rw [a,vacuum_insert hc]
    rw [integral_mul_const,integral_mul_const,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (b V h) (abs_nonneg _)
  have e (U) : Retained.insert V U ∉ liftable N t := fun j => h (by
    have a := liftable_links j
    rwa [Retained.section_links] at a)
  simp_rw [Set.indicator_of_notMem (e _),integral_zero]
  exact mul_nonneg u (integral_nonneg fun _ => vacuum_nonneg _ hc _)

theorem smooth_lift {c : SU2 → ℝ} (hc : IsCutoff c) :
    ∃ r : ℝ, 0 < r ∧ ∀ d : ℝ, 0 < d → d ≤ r →
    ∀ᶠ β : ℝ in atTop, ∀ N : ℕ+, 24*β*d^2 ≤ Real.log (N.val:ℝ) →
    ∀ t : ℝ, 0 < t → t ≤ d/256 →
    ‖expectation β c ((liftable N t).indicator (fun _ => (1 : Grassmann N)))‖ ≤
      Real.exp (-((N.val:ℝ)^2/130)) + (1/2:ℝ)^(N.val^4) := by
  obtain ⟨r,u,a⟩ := fibre_visible hc
  refine ⟨r,u,fun d p v => ?_⟩
  filter_upwards [a d p v] with β b N z t h k
  exact vacuum_lift hc _ (by linarith : t ≤ d) (by positivity)
    (fun V m => (b N z t h k V m).2)

theorem projected_support (β : ℝ) (c : SU2 → ℝ) (t : ℝ)
    (F : GaugeField (N*2) → ℝ) (U : GaugeField (N*2)) (h : U ∉ liftable N t) :
    projected β c t F (read U) = 0 := by
  have m (Y) : fill (read U) Y ∉ hardSet (N*2) t :=
    fun a => h ⟨_,a,read_fill _ _⟩
  unfold projected ratio marginal
  simp_rw [Set.indicator_of_notMem (m _),integral_zero,zero_div]

/-- This event uses only the readings. Its normalized projected sharp
expectation is exactly one for every continuous sharp action. -/
theorem sharp_lift {c : SU2 → ℝ} (hc : IsCutoff c)
    (β : ℝ) {t : ℝ} (u : 0 < t) (F : GaugeField (N*2) → ℝ) (p : Continuous F)
    (s : ∀ U ∈ hardSet (N*2) t, 0 < wilsonWeight β c U) :
    expectation β c (fun U => (projected β c t F (read U) : ℂ) •
      (liftable N t).indicator (fun _ => (1 : Grassmann N)) U) /
      expectation β c (fun U => (projected β c t F (read U) : ℂ) • (1 : Grassmann N)) = 1 := by
  have e : (fun U => (projected β c t F (read U) : ℂ) •
      (liftable N t).indicator (fun _ => (1 : Grassmann N)) U) =
      fun U => (projected β c t F (read U) : ℂ) • (1 : Grassmann N) := by
    funext U
    by_cases h : U ∈ liftable N t
    · simp [h]
    simp [projected_support β c t F U h]
  rw [e,div_self (projected_vacuum hc β u F p s).ne']

theorem smooth_lift_limit {c : SU2 → ℝ} (hc : IsCutoff c)
    (n : ℕ → ℕ+) (β t : ℕ → ℝ) (b C : ℝ) (hb : 1 < b)
    (mesh : ∀ j, b^j ≤ ((n j).val:ℝ)) (grow : Tendsto β atTop atTop)
    (bound : ∀ᶠ j in atTop, β j ≤ C * (j:ℝ))
    (shrink : Tendsto t atTop (𝓝 0)) (pos : ∀ᶠ j in atTop, 0 < t j) :
    Tendsto (fun j => expectation (β j) c
      ((liftable (n j) (t j)).indicator (fun _ => (1 : Grassmann (n j))))) atTop (𝓝 0) := by
  obtain ⟨r,u,a⟩ := smooth_lift hc
  have w : Tendsto (fun d : ℝ => 24*C*d^2) (𝓝[>] 0) (𝓝 0) := by
    have f : Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (f.pow 2).const_mul (24*C)
  have e : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d ∧ d ≤ r ∧ 24*C*d^2 < Real.log b := by
    have f : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d := self_mem_nhdsWithin
    have k : ∀ᶠ d : ℝ in 𝓝[>] 0, d < r := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds u)
    filter_upwards [f,k,w.eventually (gt_mem_nhds (Real.log_pos hb))] with d hd h q
    exact ⟨hd,h.le,q⟩
  obtain ⟨d,p,h,k⟩ := e.exists
  have y : Tendsto (fun j => ((n j).val:ℝ)) atTop atTop :=
    tendsto_atTop_mono mesh (tendsto_pow_atTop_atTop_of_one_lt hb)
  have v : Tendsto (fun j => ((n j).val:ℝ)^2 / 130) atTop atTop :=
    ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp y).atTop_div_const (by norm_num)
  have g : Tendsto (fun j => (n j).val ^ 4) atTop atTop :=
    (tendsto_pow_atTop (by decide : (4:ℕ) ≠ 0)).comp (tendsto_natCast_atTop_iff.mp y)
  have m := (Real.tendsto_exp_neg_atTop_nhds_zero.comp v).add
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).comp g)
  rw [add_zero] at m
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ m
  have l : 0 < d := p
  filter_upwards [grow.eventually (a d l h),bound,pos,
    shrink.eventually (gt_mem_nhds (show 0 < d/256 by positivity))] with j hj hj' q z
  apply hj _ _ _ q (le_of_lt z)
  refine le_trans ?_ (Real.log_le_log (pow_pos (by linarith : 0 < b) _) (mesh j))
  rw [Real.log_pow]
  have f : 24*C*d^2 < Real.log b := k
  refine le_trans ?_ (mul_le_mul_of_nonneg_left f.le (Nat.cast_nonneg j))
  linarith only [mul_le_mul_of_nonneg_right hj' (sq_nonneg d)]

/-- Even after discarding all fine links except those needed to recover
the physical words, a sequence of bounded tests separates the laws. -/
theorem projected_separation {c : SU2 → ℝ} (hc : IsCutoff c)
    (n : ℕ → ℕ+) (β : ℕ → ℝ) (x d b C : ℝ) (hd : 0 < d) (hb : 1 < b)
    (mesh : ∀ j, b^j ≤ ((n j).val:ℝ)) (grow : Tendsto β atTop atTop)
    (bound : ∀ᶠ j in atTop, β j ≤ C * (j:ℝ))
    (F : ∀ j, GaugeField (n j*2) → ℝ) (f : ∀ j, Continuous (F j)) :
    Tendsto (fun j : ℕ =>
      let t := YM.Pressure.temp (x+j*d)
      let A := (liftable (n j) t).indicator (fun _ => (1 : Grassmann (n j)))
      let R := projected (β j) c t (F j)
      expectation (β j) c (fun U => (R (read U) : ℂ) • A U) /
        expectation (β j) c (fun U => (R (read U) : ℂ) • (1 : Grassmann (n j))) -
        expectation (β j) c A) atTop (𝓝 1) := by
  have y : Tendsto (fun j : ℕ => x + j*d) atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop ((k-x)/d))] with j hj
    have u : (k-x)/d ≤ (j:ℝ) := hj
    linarith only [(div_le_iff₀ hd).mp u]
  have z : Tendsto (fun j : ℕ => YM.Pressure.temp (x+j*d)) atTop (𝓝 0) := threshold_zero.comp y
  have p : ∀ᶠ j : ℕ in atTop, 0 < YM.Pressure.temp (x+j*d) := by
    filter_upwards [y.eventually_gt_atTop 0] with j hj
    have e : 0 < x+j*d := hj
    unfold YM.Pressure.temp
    positivity
  obtain ⟨r,u,h⟩ := uniform_support hc
  have a := (tendsto_const_nhds (x:=(1:ℂ))).sub (smooth_lift_limit hc n β _ b C hb mesh grow bound z p)
  rw [sub_zero] at a
  apply a.congr'
  filter_upwards [p,z.eventually (gt_mem_nhds u)] with j hj ht
  dsimp only
  rw [sharp_lift hc _ hj _ (f j) (h _ _ _ ht.le)]

end
end Paper.Readings
