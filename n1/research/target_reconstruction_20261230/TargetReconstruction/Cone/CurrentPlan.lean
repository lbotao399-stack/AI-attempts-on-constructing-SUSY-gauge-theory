import TargetReconstruction.Cone.Power
import TargetReconstruction.Cone.Mass
import TargetReconstruction.Cone.WordsStats
import TargetReconstruction.FluxInputs.Bump

/-! N9. Eight intermediate statements, their composition and common integral bounds. -/

namespace TargetReconstruction.Cone.Current
open Complex MeasureTheory Filter Paper
open scoped Topology ContDiff Convolution
noncomputable section

abbrev E := Fin 3 → ℝ
abbrev Pt := ℝ × E
abbrev Profile := E → ℝ
abbrev FieldFn := ℝ → E → ℂ
abbrev cv {X : Type} [NormedAddCommGroup X] [MeasureSpace X]
    (f g : X → ℝ) := f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] g
def auto (b : Profile) := cv (fun x => b (-x)) b
def tr (a : E) (b : Profile) : Profile := fun x => b (x-a)
def size {X : Type} [MeasureSpace X] (b : X → ℝ) := ∫ x, ‖b x‖
def pt (s : ℝ) (x : E) : Space := WithLp.toLp 2 ((3 : Fin 4).insertNth s x)
def profile (η : ℝ → ℝ) (t : ℝ) (s : ℝ) := t⁻¹ * η (s/t)
def rho (η : ℝ → ℝ) (t : ℝ) := cv (profile η t) (profile η t)
def slice (F : FieldFn) (w : Profile) (s : ℝ) := ∫ x, w x • F s x
def avg (ρ : ℝ → ℝ) (q : ℝ → ℂ) (T : ℝ) := ∫ s, ρ (s-T) • q s
def diff (ρ : ℝ → ℝ) (q : ℝ → ℂ) (T : ℝ) := avg ρ q T - avg ρ q (-T)
def residual (F : FieldFn) (n : ℂ) (ρ : ℝ → ℝ) (T : ℝ) (w : Profile) :=
  diff ρ (slice F w) T - (w 0 * (∫ s, ρ s)) • n
def Far (w : Profile) := ∀ x, ‖x‖ < 1 → w x = 0
def Flat (w : Profile) := ∀ᶠ x in 𝓝 (0 : E), w x = w 0
def Scores (F : FieldFn) (n : ℂ) (η : ℝ → ℝ) (w : Profile) (t T : ℝ) :=
  residual F n (rho η t) T w
variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
    {d : Fin 4 → V →ₗ[ℂ] V} {J : Fin 4 → V} {D : V →ₗ[ℂ] V}
    {η : ℝ → ℝ} {b φ : Profile}
def field (G : Points V) (v u : V) (s : ℝ) (x : E) :=
  G 2 (Fin.cons (pt s x) (0 : Fin 1 → Space)) (Fin.cons v fun _ => u)
abbrev FJ (o : Ops V) (G : Points V) (J : Fin 4 → V) := field G (J 3) (o.star (J 3))
abbrev valJ (o : Ops V) (G : Points V) (J : Fin 4 → V) (D : V →ₗ[ℂ] V) :=
  G 1 0 fun _ => D (o.star (J 3))

/-- Reduce the two products, with the mass subtracted, to the relative coordinate. -/
def Reduce (o : Ops V) (G : Points V) (J : Fin 4 → V) (D : V →ₗ[ℂ] V) (η : ℝ → ℝ) (b φ : Profile) :=
  ∀ R : ℕ, 1 ≤ R → ∀ t T, 0 < t → t ≤ T →
    gram o G (currentWord J η b φ R t) T - mass η b φ R * valJ o G J D =
      Scores (FJ o G J) (valJ o G J D) η (auto (wide b φ R)) t T

/-- Both orientations of a translated pair obey the power bound. -/
def LocalBound (F : FieldFn) (η : ℝ → ℝ) (b : Profile) :=
  ∃ (K : ℕ) (C : ℝ), ∀ t T, 0 < t → t ≤ 1 → t ≤ T → ∀ a : E,
    ‖diff (rho η t) (slice F (tr a (auto b))) T‖ ≤ C / t^K

/-- Split the spatial weight as the sum of an error, a flat weight and a distant weight. -/
def Split (b φ : Profile) :=
  ∃ (h : Profile) (A : ℝ), Bump h ∧ Flat h ∧ 0 ≤ A ∧ ∀ R : ℕ, 1 ≤ R →
    ∃ (e u : Profile) (c : ℝ), Bump e ∧ Bump u ∧ Far u ∧
      size e ≤ A * R ∧ |c| ≤ A * (R:ℝ)^6 ∧ size u ≤ A * (R:ℝ)^6 ∧
      auto (wide b φ R) = cv e (auto b) + c • h + u

/-- Integrate the power bound against the small error profile. -/
def Error (F : FieldFn) (n : ℂ) (η : ℝ → ℝ) (b : Profile) :=
  ∃ (K : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ t T, 0 < t → t ≤ 1 → t ≤ T → ∀ e, Bump e →
    ‖Scores F n η (cv e (auto b)) t T‖ ≤ C * size e / t^K

/-- On a spatial plateau the sole jump is the flux through the small box. -/
def Jump (F : FieldFn) (n : ℂ) (η : ℝ → ℝ) :=
  ∀ h, Bump h → Flat h → ∃ q : ℝ → ℂ, ContDiff ℝ ∞ q ∧ ∀ t T, 0 < t → t ≤ T →
    Scores F n η h t T = diff (rho η t) q T

/-- A distant spatial integral is smooth with uniform time derivatives. -/
def Tail (F : FieldFn) :=
  ∀ k : ℕ, ∃ C : ℝ, ∀ u, Bump u → Far u → ContDiff ℝ ∞ (slice F u) ∧
    ∀ s, |s| ≤ 2 → ‖iteratedDeriv k (slice F u) s‖ ≤ C * size u

/-- Time averaging preserves derivative bounds and the difference is odd. -/
def Average (η : ℝ → ℝ) :=
  ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t, 0 < t → t ≤ 1 → ∀ q : ℝ → ℂ, ContDiff ℝ ∞ q →
    ContDiff ℝ ∞ (diff (rho η t) q) ∧ (∀ s, diff (rho η t) q (-s) = -diff (rho η t) q s) ∧
    ∀ B : ℝ, (∀ s, |s| ≤ 2 → ‖iteratedDeriv k q s‖ ≤ B) →
      ∀ s, |s| ≤ 1 → ‖iteratedDeriv k (diff (rho η t) q) s‖ ≤ C * B

/-- Spatial linearity at separated times. -/
def Linear (F : FieldFn) (n : ℂ) (η : ℝ → ℝ) :=
  ∀ t T, 0 < t → t ≤ T → ∀ e h u, Bump e → Bump h → Bump u → ∀ c : ℝ,
    Scores F n η (e + c • h + u) t T =
      Scores F n η e t T + c • Scores F n η h t T + Scores F n η u t T

section
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasureSpace X] [BorelSpace X] [Measure.IsAddHaarMeasure (volume : Measure X)] {f g : X → ℝ}

theorem bump_cv (hf : Bump f) (hg : Bump g) : Bump (cv f g) :=
  ⟨hg.2.contDiff_convolution_right _ hf.1.continuous.locallyIntegrable hg.1,
    hf.2.convolution _ hg.2⟩

omit [FiniteDimensional ℝ X] [MeasureSpace X] [BorelSpace X] [Measure.IsAddHaarMeasure (volume : Measure X)] in
theorem bump_neg (hf : Bump f) : Bump (fun x => f (-x)) :=
  ⟨hf.1.comp contDiff_neg, hf.2.comp_homeomorph (Homeomorph.neg X)⟩

theorem bump_auto (hb : Bump b) : Bump (auto b) := bump_cv (bump_neg hb) hb
end

theorem order (k : ℕ) : (k : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr (le_top : (k : ℕ∞) ≤ ⊤)

/-- Assemble the spatial decomposition and the time estimates. -/
theorem assemble (hb : Bump b) (r : Reduce o G J D η b φ) (s : Split b φ)
    (eB : Error (FJ o G J) (valJ o G J D) η b)
    (jump : Jump (FJ o G J) (valJ o G J D) η)
    (tail : Tail (FJ o G J)) (av : Average η)
    (lin : Linear (FJ o G J) (valJ o G J D) η) :
    OddEstimate (fun R t => gram o G (currentWord J η b φ R t))
      (fun R => mass η b φ R * valJ o G J D) 1 6 := by
  obtain ⟨h,A,hh,hf,hA,hs⟩ := s
  obtain ⟨q,hq,hj⟩ := jump h hh hf
  obtain ⟨K,B,hB,heB⟩ := eB
  refine ⟨K, fun k => ?_⟩
  obtain ⟨C,hC,hav⟩ := av k
  obtain ⟨L,hL⟩ := tail k
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := (-2:ℝ)) (b := 2)).exists_bound_of_continuousOn
    (hq.continuous_iteratedDeriv (m := k) (order k)).continuousOn
  refine ⟨max (B*A) (A*(C*|M|) + C*(|L| *A)), fun R hR t ht ht' => ?_⟩
  obtain ⟨e,u,c,he,hu,hfu,ese,cs,us,eq⟩ := hs R hR
  obtain ⟨hq',oq,bq⟩ := hav t ht ht' q hq
  obtain ⟨hu',bu⟩ := hL u hu hfu
  obtain ⟨hu'',ou,bu'⟩ := hav t ht ht' _ hu'
  refine ⟨fun T => c • diff (rho η t) q T + diff (rho η t) (slice (FJ o G J) u) T,
    ((contDiff_const (c := c)).smul hq').add hu'', fun T => by dsimp only; rw [oq, ou, smul_neg, neg_add_rev, add_comm], ?_, ?_⟩
  · intro T hT
    have b1 := bq |M| (fun x hx => (hM x (abs_le.mp hx)).trans (le_abs_self M)) T hT
    have su : 0 ≤ size u := integral_nonneg fun _ => norm_nonneg _
    have b2 := bu' (|L| * size u) (fun x hx => (bu x hx).trans
      (mul_le_mul_of_nonneg_right (le_abs_self L) su)) T hT
    have cq : ContDiff ℝ ∞ (fun s => c • diff (rho η t) q s) := (contDiff_const (c := c)).smul hq'
    rw [iteratedDeriv_fun_add (cq.contDiffAt.of_le (order k)) (hu''.contDiffAt.of_le (order k)),
      iteratedDeriv_fun_const_smul (hq'.contDiffAt.of_le (order k)), show (R:ℝ)^(6:ℤ) = (R:ℝ)^6 by exact zpow_natCast _ 6]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    refine le_trans (add_le_add (mul_le_mul cs b1 (norm_nonneg _) (by positivity))
      (b2.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left us (abs_nonneg L)) hC))) ?_
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right (le_max_right (B*A) (A*(C*|M|) + C*(|L| *A))) (pow_nonneg (Nat.cast_nonneg R) 6))
  · intro T hT _
    dsimp only
    rw [r R hR t T ht hT, eq, lin t T ht hT _ _ _ (bump_cv he (bump_auto hb)) hh hu, hj t T ht hT]
    have eu : Scores (FJ o G J) (valJ o G J D) η u t T = diff (rho η t) (slice (FJ o G J) u) T := by
      simp [Scores, residual, hfu 0 (by simp)]
    rw [eu, add_assoc, add_sub_cancel_right, zpow_one]
    refine (heB t T ht ht' hT e he).trans (div_le_div_of_nonneg_right ?_ (by positivity))
    exact (mul_le_mul_of_nonneg_left ese hB).trans (by rw [← mul_assoc]; gcongr; exact le_max_left _ _)

end
end TargetReconstruction.Cone.Current

namespace TargetReconstruction.Cone.Current
open Complex MeasureTheory Filter Paper Function Metric
open scoped Topology ContDiff Convolution
noncomputable section

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasureSpace X] [BorelSpace X] [Measure.IsAddHaarMeasure (volume : Measure X)] {f g : X → ℝ}

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [BorelSpace X] [Measure.IsAddHaarMeasure (volume : Measure X)] in
theorem size_nn (f : X → ℝ) : 0 ≤ size f := integral_nonneg fun _ => norm_nonneg _

omit [FiniteDimensional ℝ X] in
theorem integ (hf : Bump f) : Integrable f := hf.1.continuous.integrable_of_hasCompactSupport hf.2

theorem cv_size (hf : Bump f) (hg : Bump g) : size (cv f g) ≤ size f * size g := by
  let L := ContinuousLinearMap.mul ℝ ℝ
  have h := integral_convolution L (integ hf).norm (integ hg).norm
  refine le_trans ?_ h.le
  have hi := (integ hf).norm.integrable_convolution L (integ hg).norm
  apply integral_mono (integ (bump_cv hf hg)).norm hi
  intro x
  simp only [cv, convolution_mul, L]
  simpa only [norm_mul] using (norm_integral_le_integral_norm (μ := volume)
    (fun y => f y * g (x-y)))

omit [FiniteDimensional ℝ X] in
theorem norm_int_smul {F : X → ℂ} (hf : Bump f) {C : ℝ} (h : ∀ x, f x ≠ 0 → ‖F x‖ ≤ C) :
    ‖∫ x, f x • F x‖ ≤ C * size f := by
  unfold size
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le ((integ hf).norm.const_mul C) (Eventually.of_forall fun x => ?_)
  by_cases hx : f x = 0
  · simp [hx]
  rw [norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_right (h x hx) (norm_nonneg _)

omit [NormedSpace ℝ X] [FiniteDimensional ℝ X] in
theorem tower (G : ℕ → ℝ → X → ℂ) (K : Set X) (hk : IsCompact K)
    (hc : ∀ n, Continuous (uncurry (G n)))
    (hz : ∀ n t x, x ∉ K → G n t x = 0)
    (hd : ∀ n t x, HasDerivAt (fun s => G n s x) (G (n+1) t x) t) :
    ContDiff ℝ ∞ (fun t => ∫ x, G 0 t x) ∧
    ∀ n, iteratedDeriv n (fun t => ∫ x, G 0 t x) = fun t => ∫ x, G n t x := by
  have hi (n : ℕ) (s : ℝ) : Integrable (G n s) :=
    ((hc n).comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hk fun x hx =>
        Classical.byContradiction fun he => hx (hz n s x he))
  have der (n : ℕ) (t : ℝ) : HasDerivAt (fun s => ∫ x, G n s x) (∫ x, G (n+1) t x) t := by
    obtain ⟨C,hC⟩ := ((isCompact_closedBall t 1).prod hk).exists_bound_of_continuousOn
      (hc (n+1)).continuousOn
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := G n) (F' := G (n+1))
      (closedBall_mem_nhds t (by norm_num : (0:ℝ) < 1))
      (Eventually.of_forall fun s => (hi n s).aestronglyMeasurable) (hi n t)
      (hi (n+1) t).aestronglyMeasurable ?_
      ((integrableOn_const hk.measure_lt_top.ne (C := C)).integrable_indicator hk.measurableSet)
      (Eventually.of_forall fun x s _ => hd n s x)).2
    refine Eventually.of_forall fun x s hs => ?_
    by_cases h : x ∈ K
    · rw [Set.indicator_of_mem h]; exact hC (s,x) ⟨hs,h⟩
    simp [h, hz _ _ _ h]
  have it (n : ℕ) : iteratedDeriv n (fun t => ∫ x, G 0 t x) = fun t => ∫ x, G n t x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [iteratedDeriv_succ, ih]
      exact funext fun t => (der n t).deriv
  refine ⟨contDiff_of_differentiable_iteratedDeriv fun n _ => ?_, it⟩
  rw [it]
  exact fun t => (der n t).differentiableAt

end
end TargetReconstruction.Cone.Current
