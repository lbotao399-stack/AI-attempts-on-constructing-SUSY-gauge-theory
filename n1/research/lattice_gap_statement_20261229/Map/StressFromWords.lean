import LatticeGap.Nodes
import GoT.Proof.PointField
import XuGap.ChartDensity
import GoT.Lib.Energy
import XuGap.FixedProfile
import XuGap.FixedWall
import XuGap.HookObservable

/-! `StressCharge` from one matrix element at large radius.

Upstream: `RaisedStress.profile_fixed`, `wall_fixed`, `wall_constant` (the mechanism of
`full_stress_ward`). For a conserved even tensor the commutator with a local field does not depend on
the time profile or on the wall. So it is enough to know, for one time profile, that the matrix
elements between local vectors have the right limit points as the radius grows. -/

noncomputable section
open Filter Topology MeasureTheory Set GoT Complex XuGap
open scoped ContDiff ComplexConjugate InnerProductSpace

namespace LatticeGap.U13

variable (T : Theory)

/-- The commutator with a field. -/
def ad (A : Module.End ℂ T.U.smooth) : Module.End ℂ T.U.smooth →ₗ[ℂ] Module.End ℂ T.U.smooth :=
  LinearMap.mulRight ℂ A - LinearMap.mulLeft ℂ A

theorem ad_apply (A X) : ad T A X = X * A - A * X := rfl

/-- **Open.** One time profile, matrix elements between local vectors, a sequence of radii that may
depend on everything. -/
def StressWords : Prop :=
  ∀ ν V (h : Test), HasCompactSupport h → ∀ v ∈ T.localVectors, ∀ w ∈ T.localVectors,
    ∀ ε R : ℝ, 0 < ε → ∃ t : ℝ, R ≤ t ∧ ∀ f : Test, (∀ x, f x = ((fixedProfile t).val x : ℂ)) →
      ‖⟪(w : T.H), (ad T (T.field V h) (T.field (T.momentumDensity ν) f - T.U.P ν) v : T.H)⟫_ℂ‖ < ε

theorem exists_test : ∃ E : HookFn →ₗ[ℝ] Test, ∀ f : HookFn, HasCompactSupport f.val →
    ∀ x, E f x = (f.val x : ℂ) := by
  let S : Submodule ℝ HookFn :=
    { carrier := {f | HasCompactSupport f.val}
      add_mem' := fun ha hb => HasCompactSupport.add ha hb
      zero_mem' := HasCompactSupport.zero
      smul_mem' := fun c f hf => HasCompactSupport.smul_left (f := fun _ => c) hf }
  let g : S →ₗ[ℝ] Test :=
    { toFun := fun f => realSpaceTest f.1 f.2
      map_add' := fun f g => by ext x; exact Complex.ofReal_add _ _
      map_smul' := fun c f => by ext x; exact Complex.ofReal_mul _ _ }
  obtain ⟨E, hE⟩ := g.exists_extend
  refine ⟨E, fun f hf x => ?_⟩
  have := LinearMap.congr_fun hE ⟨f, hf⟩
  exact congrArg (fun k : Test => k x) this

theorem spaceSq_eq (x : E4) : spaceSq x = ‖spatialPart x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [spaceSq, spatialPart, splitPosition]

theorem spacelike_of_apart {f g : Test} (h : apart (tsupport f) (tsupport g)) : Spacelike f g := by
  intro x hx y hy
  have := h x hx y hy
  have e : ‖x - y‖ ^ 2 = (x 0 - y 0) ^ 2 + spaceSq (x - y) := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
    simp [spaceSq]
  linarith

variable {T}

/-- Coefficients: `T ν 0 = φ(momentumDensity ν)` and the divergence is the one of the labels. -/
def cf (ν μ : Fin 4) : ℂ := (if ν = 0 then -1 else I) * (if μ = 0 then 1 else -I)

/-- The commutator with a local field, as an upstream conserved tensor. -/
def raised (hf : Fields T) (hl : Locality T) (even : ∀ μ ν, T.par (T.Θ μ ν) = T.Θ μ ν)
    (cons : ∀ ν, ∑ μ, T.der μ (T.Θ μ ν) = 0) (E : HookFn →ₗ[ℝ] Test)
    (hE : ∀ f : HookFn, HasCompactSupport f.val → ∀ x, E f x = (f.val x : ℂ)) (V : T.L) (h : Test) :
    RaisedStress (Module.End ℂ T.U.smooth) (tsupport h) where
  T ν μ := ((ad T (T.field V h) ∘ₗ (cf ν μ • T.field (T.Θ μ ν))).restrictScalars ℝ) ∘ₗ E
  conserve ν f hc := by
    have d (μ) : T.field (T.der μ (T.Θ μ ν)) (E f) =
        (if μ = 0 then -I else -1) • T.field (T.Θ μ ν) (E (hookD μ f)) := by
      refine hf.field_der _ _ _ _ fun x => ?_
      rw [hE _ (compact_hookD μ hc)]
      have e : (E f : E4 → ℂ) = fun y => (f.val y : ℂ) := funext (hE f hc)
      rw [e]
      have := Complex.ofRealCLM.hasFDerivAt.comp x (hook_diff f x).hasFDerivAt
      rw [show (fun y => (f.val y : ℂ)) = Complex.ofRealCLM ∘ f.val from rfl, this.fderiv]; rfl
    have s : ∑ μ, T.field (T.der μ (T.Θ μ ν)) (E f) = 0 := by
      rw [← LinearMap.sum_apply, ← map_sum, cons ν]; simp
    simp only [d] at s
    have k (μ : Fin 4) : cf ν μ • T.field (T.Θ μ ν) (E (hookD μ f)) =
        (I * if ν = 0 then -1 else I) •
          ((if μ = 0 then -I else -1 : ℂ) • T.field (T.Θ μ ν) (E (hookD μ f))) := by
      rw [smul_smul]; congr 1; unfold cf; split_ifs <;> ring_nf <;> simp
    change ∑ μ, ad T (T.field V h) (cf ν μ • T.field (T.Θ μ ν) (E (hookD μ f))) = 0
    rw [← map_sum]
    simp only [k]
    rw [← Finset.smul_sum, s, smul_zero, map_zero]
  locality ν μ := by
    intro f hc ha
    have t : tsupport (E f) = tsupport f.val := by
      have e : (E f : E4 → ℂ) = fun y => (f.val y : ℂ) := funext (hE f hc)
      rw [e]
      exact congrArg closure (by ext x; simp [Function.mem_support])
    have := hl.local_even _ V (even μ ν) (E f) h (spacelike_of_apart (by rwa [t]))
    change ad T (T.field V h) (cf ν μ • T.field (T.Θ μ ν) (E f)) = 0
    rw [map_smul, ad_apply, this, sub_self, smul_zero]

theorem raised_zero (hf : Fields T) (hl : Locality T) (even) (cons) (E) (hE) (V : T.L) (h : Test)
    (ν) (f : HookFn) : (raised hf hl even cons E hE V h).T ν 0 f =
      ad T (T.field V h) (T.field (T.momentumDensity ν) (E f)) := by
  change ad T _ (cf ν 0 • T.field (T.Θ 0 ν) (E f)) = _
  unfold cf Theory.momentumDensity
  by_cases h0 : ν = 0
  · subst h0; simp only [if_true, one_mul, mul_one, map_smul, LinearMap.smul_apply]
  · simp [h0]

/-- A smooth vector orthogonal to the local vectors is zero. -/
theorem ortho (hf : Fields T) (u : T.U.smooth)
    (h : ∀ w ∈ T.localVectors, ⟪(w : T.H), (u : T.H)⟫_ℂ = 0) : u = 0 := by
  by_contra hn
  have p : 0 < ‖(u : T.H)‖ := norm_pos_iff.mpr (by simpa using hn)
  obtain ⟨w, hw, hd⟩ := hf.cyclic u 0 _ p
  rw [GoT.Point.energy_zero] at hd
  have e : ⟪((u - w : T.U.smooth) : T.H), (u : T.H)⟫_ℂ = ⟪(u : T.H), (u : T.H)⟫_ℂ := by
    rw [Submodule.coe_sub, inner_sub_left, h w hw, sub_zero]
  have b := norm_inner_le_norm (𝕜 := ℂ) ((u - w : T.U.smooth) : T.H) (u : T.H)
  rw [e, inner_self_eq_norm_sq_to_K] at b
  have b' : ‖(u : T.H)‖ ^ 2 ≤ ‖((u - w : T.U.smooth) : T.H)‖ * ‖(u : T.H)‖ := by simpa using b
  nlinarith

def HasAdj (A : Module.End ℂ T.U.smooth) : Prop :=
  ∃ B : Module.End ℂ T.U.smooth, ∀ v w : T.U.smooth, ⟪(w : T.H), (A v : T.H)⟫_ℂ = ⟪(B w : T.H), (v : T.H)⟫_ℂ

theorem HasAdj.mul {A B : Module.End ℂ T.U.smooth} (ha : HasAdj A) (hb : HasAdj B) : HasAdj (A * B) := by
  obtain ⟨A', ha⟩ := ha; obtain ⟨B', hb⟩ := hb
  exact ⟨B' * A', fun v w => by rw [Module.End.mul_apply, ha, hb]; rfl⟩
theorem HasAdj.sub {A B : Module.End ℂ T.U.smooth} (ha : HasAdj A) (hb : HasAdj B) : HasAdj (A - B) := by
  obtain ⟨A', ha⟩ := ha; obtain ⟨B', hb⟩ := hb
  exact ⟨A' - B', fun v w => by
    simp only [LinearMap.sub_apply, Submodule.coe_sub, inner_sub_right, inner_sub_left, ha, hb]⟩
theorem adj_P (μ) : HasAdj (T.U.P μ) := ⟨T.U.P μ, fun v w => GoT.Energy.P_symm T.U μ v w⟩
theorem adj_field (hf : Fields T) (V) (h : Test) : HasAdj (T.field V h) := by
  obtain ⟨h', e⟩ : ∃ h' : Test, ∀ x, h' x = conj (h x) :=
    ⟨{ toFun := fun x => conj (h x)
       smooth' := Complex.conjCLE.contDiff.comp h.smooth'
       decay' := fun k n => by
        obtain ⟨C, hC⟩ := h.decay' k n
        exact ⟨C, fun x => by
          have := Complex.conjLIE.norm_iteratedFDeriv_comp_left (𝕜 := ℝ) (f := h.toFun) x n
          exact (congrArg (‖x‖ ^ k * ·) this).le.trans (hC x)⟩ }, fun _ => rfl⟩
  exact ⟨T.field (T.star V) h', fun v w => hf.field_star V h h' e v w⟩

/-- An operator with an adjoint is zero when its matrix elements between local vectors are. -/
theorem zero_of_local (hf : Fields T) {A : Module.End ℂ T.U.smooth} (ha : HasAdj A)
    (h : ∀ v ∈ T.localVectors, ∀ w ∈ T.localVectors, ⟪(w : T.H), (A v : T.H)⟫_ℂ = 0) : A = 0 := by
  obtain ⟨B, hB⟩ := ha
  refine LinearMap.ext fun v => ortho hf _ fun w hw => ?_
  have : B w = 0 := ortho hf _ fun z hz => by
    rw [← inner_conj_symm, ← hB, h z hz w hw, map_zero]
  rw [hB, this]; simp

set_option maxHeartbeats 1600000 in
/-- **U13, stress.** The node follows from conservation, locality and `StressWords`. -/
theorem stressCharge (hf : Fields T) (hl : Locality T) (even : ∀ μ ν, T.par (T.Θ μ ν) = T.Θ μ ν)
    (cons : ∀ ν, ∑ μ, T.der μ (T.Θ μ ν) = 0) (hw : StressWords T) : StressCharge T := by
  intro ν V h f ρ τ r hd hr ⟨hc, η, χ, hfx, hη, hm, hχ⟩
  obtain ⟨E, hE⟩ := exists_test
  let B := raised hf hl even cons E hE V h
  have hcone : tsupport h ⊆ localCone ρ := fun x hx => by
    have := hd x hx
    rw [spaceSq_eq, Real.sqrt_sq (norm_nonneg _)] at this
    exact this.le
  have hcomp : HasCompactSupport h := (isCompact_closedBall (0 : E4) ρ).of_isClosed_subset
    (isClosed_tsupport _) fun x hx => by
      rw [Metric.mem_closedBall, dist_zero_right]; exact (split_norm x).trans (hcone hx)
  /- the time profile is smooth -/
  have χ0 : χ 0 = 1 := hχ 0 (by simp [sq_nonneg])
  have η_eq : η = fun t => (f (EuclideanSpace.single 0 t)).re := by
    funext t
    have : (fun k : Fin 3 => (EuclideanSpace.single (0 : Fin 4) t : E4) k.succ) = 0 := by
      funext k; simp [Fin.succ_ne_zero]
    rw [hfx, this, χ0]; simp
  have hη' : ContDiff ℝ ∞ η := by
    rw [η_eq]
    refine Complex.reCLM.contDiff.comp (f.smooth'.comp ?_)
    refine contDiff_euclidean.mpr fun i => ?_
    simp only [EuclideanSpace.single_apply]
    split_ifs
    exacts [contDiff_id, contDiff_const]
  let g : HookFn := ⟨fun x => (f x).re, Complex.reCLM.contDiff.comp f.smooth'⟩
  have gf (x) : (g.val x : ℂ) = f x := by
    change (((f x).re : ℝ) : ℂ) = f x; rw [hfx]; simp
  have gc : HasCompactSupport g.val := hc.comp_left (g := Complex.re) (by simp)
  have Eg : E g = f := by ext x; rw [hE g gc, gf]
  /- a large radius -/
  let R : ℝ := max 1 (max (|τ| + 1) (max (|ρ| + 1) |r|))
  have R1 : 1 ≤ R := le_max_left _ _
  have R0 : 0 < R := by linarith
  have Rτ : |τ| + 1 ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have Rρ : |ρ| + 1 ≤ R := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have Rr : |r| ≤ R := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have ρR : ρ < R := by linarith [le_abs_self ρ]
  have hs : ∀ s, R < |s| → η s = 0 := fun s hsR => by
    refine Classical.byContradiction fun hn => ?_
    have := hη (subset_tsupport _ hn)
    have : |s| ≤ τ := abs_le.mpr this
    linarith [le_abs_self τ]
  have shell : apart (hookShell R) (tsupport h) := fun x hx y hy =>
    stress_strip ρR x ⟨hx.1.1, hx.2⟩ y (hcone hy)
  /- replace the wall -/
  let g' : HookFn := hookChi R * timeLift η hη'
  have hg' (x) : g'.val x = (hookWall (R⁻¹ • spatialPart x)) * η (timePart x) := by
    change (hookChi R).val x * _ = _; rw [hookChi_apply]; rfl
  have gc' : HasCompactSupport g'.val := hookChi_compact R0 (fun x hx => hs _ hx)
  have wall : B.T ν 0 g = B.T ν 0 g' := by
    rw [← sub_eq_zero, ← map_sub]
    refine B.locality ν 0 _ (by simpa [sub_eq_add_neg] using gc.add gc'.neg') fun x hx y hy => ?_
    have cl : tsupport (g - g').val ⊆ {x | |timePart x| ≤ τ ∧ r ≤ ‖spatialPart x‖} := by
      refine closure_minimal (fun x hx => ?_) ((isClosed_le timePart.continuous.abs continuous_const).inter
        (isClosed_le continuous_const spatialPart.continuous.norm))
      change (f x).re - g'.val x ≠ 0 at hx
      rw [hfx, hg', Complex.ofReal_re] at hx
      constructor
      · refine Classical.byContradiction fun hn => ?_
        have : η (x 0) = 0 := by
          refine Classical.byContradiction fun hz => ?_; exact hn (abs_le.mpr (hη (subset_tsupport _ hz)))
        have t : η (timePart x) = 0 := this
        exact hx (by rw [this, t]; simp)
      · refine le_of_not_gt fun hn => ?_
        apply hx
        have r0 : 0 < r := (norm_nonneg _).trans_lt hn
        have a : χ (fun k => x k.succ) = 1 := hχ _ (by
          have := spaceSq_eq x
          unfold spaceSq at this
          rw [this]; exact pow_le_pow_left₀ (norm_nonneg _) hn.le 2)
        have b := hookChi_one R0 x (by linarith [le_abs_self r])
        rw [hookChi_apply] at b
        rw [a, b]; change η (x 0) * 1 - 1 * η (x 0) = 0; ring
    obtain ⟨h1, h2⟩ := cl hx
    have h3 : |timePart y| + ‖spatialPart y‖ ≤ ρ := hcone hy
    have hlt : ‖timePart (x - y)‖ < ‖spatialPart (x - y)‖ := by
      rw [map_sub, map_sub, Real.norm_eq_abs]
      linarith [abs_sub (timePart x) (timePart y), norm_sub_norm_le (spatialPart x) (spatialPart y),
        abs_nonneg (timePart y), norm_nonneg (spatialPart y)]
    have e : ‖x - y‖ ^ 2 = (x 0 - y 0) ^ 2 + ‖spatialPart (x - y)‖ ^ 2 := by
      rw [← spaceSq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]; simp [spaceSq]
    have e' : ‖timePart (x - y)‖ ^ 2 = (x 0 - y 0) ^ 2 := by
      rw [Real.norm_eq_abs, sq_abs]; rfl
    rw [e, ← e']
    nlinarith [norm_nonneg (timePart (x - y))]
  /- replace the time profile -/
  have prof : B.T ν 0 g' = B.T ν 0 (fixedProfile R) :=
    B.profile_fixed R1 shell hη' hs hm (φ := fun y => hookWall (R⁻¹ • y))
      (fun y hy => hookWall.one_of_mem_closedBall (by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
          inv_mul_le_iff₀ R0]
        change _ ≤ R * 2; linarith))
      (fun y hy => hookWall.zero_of_le_dist (by
        rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity), le_inv_mul_iff₀ R0]
        change R * 3 ≤ _; linarith)) hg' ν
  /- the limit -/
  have val : ad T (T.field V h) (T.field (T.momentumDensity ν) (E (fixedProfile R)) - T.U.P ν) = 0 := by
    refine zero_of_local hf ?_ fun v hv w hw' => ?_
    · have a := (adj_field hf (T.momentumDensity ν) (E (fixedProfile R))).sub (adj_P ν)
      exact (a.mul (adj_field hf V h)).sub ((adj_field hf V h).mul a)
    · refine Classical.byContradiction fun hn => ?_
      obtain ⟨t, ht, k⟩ := hw ν V h hcomp v hv w hw' _ R (norm_pos_iff.mpr hn)
      have k := k (E (fixedProfile t)) (hE _ (fixedProfile_compact (R1.trans ht)))
      have c := B.wall_constant R1 ρR hcone ht ν
      rw [show B.T ν 0 _ = _ from raised_zero hf hl even cons E hE V h ν _,
        show B.T ν 0 _ = _ from raised_zero hf hl even cons E hE V h ν _] at c
      rw [map_sub, ← c, ← map_sub] at k
      exact lt_irrefl _ k
  have fin : ad T (T.field V h) (T.field (T.momentumDensity ν) f) = ad T (T.field V h) (T.U.P ν) := by
    have := wall.trans prof
    rw [show B.T ν 0 _ = _ from raised_zero hf hl even cons E hE V h ν _,
        show B.T ν 0 _ = _ from raised_zero hf hl even cons E hE V h ν _, Eg] at this
    rw [this, ← sub_eq_zero, ← map_sub, val]
  rw [ad_apply, ad_apply] at fin
  exact fin


end LatticeGap.U13
