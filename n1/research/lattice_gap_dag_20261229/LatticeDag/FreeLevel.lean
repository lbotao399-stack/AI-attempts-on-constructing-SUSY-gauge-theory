import LatticeDag.FieldNodes

/-!
# `FreeLimit` in the form of the note

In the note a field at the scale `r q` is a finite sum over multi-indices `γ`: a label of `P.R` on the test function `∂^γ h`.
`FreeLimitLevel` says this. `freeLimit_iff` proves that it is equivalent to `FreeLimit`, with the leaves `PointFunctions`, `Derivatives` and
`ReflectionPositivity`. The step between them is integration by parts, for all correlation functions and any slot (`S_ders`, `S_star_ders`).
-/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace Topology
open MeasureTheory Filter Complex Matrix GoT GoT.Theory LatticeGap Module Function

namespace LatticeDag
namespace FieldNodes

/-! ## Derivatives and the reflection of test functions -/

/-- `∂_{μ₁} ⋯ ∂_{μₖ} f` for the list `[μ₁, …, μₖ]`. -/
def dts : List (Fin 4) → Test → Test
  | [], f => f
  | μ :: l, f => dt μ (dts l f)

/-- The derivatives of a label. The first direction of the list acts first. Up to null labels the order plays no role. -/
def Ops.ders (o : Ops) : List (Fin 4) → Module.End ℂ Label
  | [] => 1
  | μ :: l => o.ders l * o.der μ

/-- The order `|γ|` of a multi-index. -/
def order (γ : Fin 4 → ℕ) : ℕ := γ 0 + γ 1 + γ 2 + γ 3

/-- The directions of a multi-index: `γ 0` times `0`, then `γ 1` times `1`, and so on. -/
def dirs (γ : Fin 4 → ℕ) : List (Fin 4) :=
  List.replicate (γ 0) 0 ++ List.replicate (γ 1) 1 ++ List.replicate (γ 2) 2 ++ List.replicate (γ 3) 3

/-- `∂^γ f = ∂₀^γ₀ ∂₁^γ₁ ∂₂^γ₂ ∂₃^γ₃ f`. -/
def pd (γ : Fin 4 → ℕ) (f : Test) : Test := dts (dirs γ) f

/-- The multi-indices with `|γ| ≤ n / 2`. -/
def multi (n : ℕ) : Finset (Fin 4 → ℕ) := (Fintype.piFinset fun _ => Finset.range (n + 1)).filter fun γ => 2 * order γ ≤ n

/-- The reflection at time zero as a linear map. -/
def flipE : E4 ≃L[ℝ] E4 := LinearEquiv.toContinuousLinearEquiv
  { toFun := flip
    invFun := flip
    map_add' := fun x y => by simp only [flip, PiLp.add_apply, mul_add, add_smul]; abel
    map_smul' := fun c x => by
      simp only [flip, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, smul_sub, smul_smul]; congr 2; ring
    left_inv := flip_flip
    right_inv := flip_flip }

/-- The reflected test function: `(θf)(x) = conj f(-x₀, x₁, x₂, x₃)`. -/
def theta (f : Test) : Test := cj (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ flipE f)

/-! ## The leaf -/

/-- `CanonicalSize` in the form of the note. The part of dimension `k/2` in the component `γ` has the size `r q ^ (k/2 + |γ| - 4)`, up to
`r q ^ (-ε)`: a field of dimension `k/2` on `∂^γ h`, with `h` a fixed function scaled to `r q`, has the size `r q ^ (4 - k/2 - |γ|)`.
Source: Symmetry note, Lemma 3 (a), `|v_{w,γ}| ≤ C P_q^C M_{0,q}^{4 - w - |γ| + ε}`. -/
def CanonicalSizeLevel {n : ℕ} (r : ℕ → ℝ) (T : ℕ → (γ : Fin 4 → ℕ) → Label.dim n →ₗ[ℂ] Label.dim (n - 2 * order γ)) : Prop :=
  ∃ A : ℕ → (Fin 4 → ℕ) → ℕ → Label.dim n →ₗ[ℂ] Label, (∀ q γ k V, A q γ k V ∈ Label.dim k) ∧
    (∀ q, ∀ γ ∈ multi n, ∀ V, (T q γ V : Label) =
      ∑ k ∈ Finset.range (n - 2 * order γ + 1), ((r q ^ ((k : ℝ) / 2 + order γ - 4) : ℝ) : ℂ) • A q γ k V) ∧
    ∀ ε : ℝ, 0 < ε → ∀ γ k V (l : Label →ₗ[ℂ] ℂ), ∃ C : ℝ, ∀ q, ‖l (A q γ k V)‖ ≤ C * r q ^ (-ε)

/-- No hypothesis of the final theorems (`null_from_sectors` gives `NullFields` from `SectorFreeLimit`); used on paper in the proof of `SectorFreeLimit`.

At short distance the two-point functions of suitable fields tend to those of the free theory. The field at the scale `r q` is
that of the note, `O^[q](V; h) = Σ_γ O(T q γ V; ∂^γ h)`: the component `γ` is a label of dimension at most `n/2 - |γ|`. Its reflection is
`Σ_γ O((T q γ V)*; θ ∂^γ h)`, where `θ` acts on the function `∂^γ h`, after the derivative. So no sign of the time direction occurs.
Source: Short distance §1 (3), (4) and Theorem 1 (9) for two fields, Theorem 5 for the reflected field; Symmetry, Lemma 3 (a), for `CanonicalSizeLevel` (printed for `ε = 1/100`, its proof gives every `ε > 0`); Field equations,
Lemma 1, for the last clause. -/
def FreeLimitLevel (P : Programme) (E : Euclid P) : Prop :=
  ∀ (s : Selection P.R) (n : ℕ), ∃ (r : ℕ → ℝ) (T : ℕ → (γ : Fin 4 → ℕ) → Label.dim n →ₗ[ℂ] Label.dim (n - 2 * order γ))
    (m : ℕ) (g : Fin m → Test) (h : ℕ → Fin m → Test) (Γ : Label.dim n → Label.dim n → ℂ),
    (∀ q, 0 < r q) ∧ Tendsto r atTop (𝓝 0) ∧ CanonicalSizeLevel r T ∧
    (∀ a, HasCompactSupport (g a) ∧ ∀ x ∈ tsupport (g a), 0 < x 0) ∧
    (∀ q a x, h q a (r q • x) = g a x) ∧
    (∀ V W, Tendsto (fun q => ∑ a, ∑ γ' ∈ multi n, ∑ γ ∈ multi n,
      s.S 2 ![(E.o s).star (T q γ' W), (T q γ V : Label)] ![theta (pd γ' (h q a)), pd γ (h q a)]) atTop (𝓝 (Γ W V))) ∧
    ∀ V, Γ V V = 0 → V.1 ∈ freeNull

/-! ## Test functions -/

theorem theta_apply (f : Test) (x : E4) : theta f x = conj (f (flip x)) := rfl

theorem theta_theta (f : Test) : theta (theta f) = f := by
  ext x; rw [theta_apply, theta_apply, flip_flip, conj_conj]

theorem theta_supp {f : Test} {x : E4} (h : x ∈ tsupport (theta f)) : flip x ∈ tsupport f := by
  have e : (theta f : E4 → ℂ) = (conj ∘ f) ∘ flip := rfl
  rw [e] at h
  exact closure_mono (Function.support_comp_subset (map_zero _) _) (tsupport_preimage (conj ∘ f) flip_continuous h)

theorem theta_compact {f : Test} (h : HasCompactSupport f) : HasCompactSupport (theta f) := by
  have e : (theta f : E4 → ℂ) = (conj ∘ f) ∘ flip := rfl
  rw [e]
  exact (h.comp_left (map_zero _)).comp_homeomorph ⟨⟨flip, flip, flip_flip, flip_flip⟩, flip_continuous, flip_continuous⟩

theorem dt_supp (μ : Fin 4) (f : Test) : tsupport (dt μ f) ⊆ tsupport f := by
  refine closure_minimal (fun x hx => ?_) (isClosed_tsupport f)
  by_contra n
  refine hx ?_
  rw [dt_apply, image_eq_zero_of_nmem_tsupport fun h => n (tsupport_fderiv_subset ℝ h)]; rfl

theorem dts_supp : ∀ (l : List (Fin 4)) (f : Test), tsupport (dts l f) ⊆ tsupport f
  | [], _ => subset_rfl
  | μ :: l, f => (dt_supp μ _).trans (dts_supp l f)

theorem theta_mono {f g : Test} (h : tsupport f ⊆ tsupport g) : tsupport (theta f) ⊆ tsupport (theta g) := fun x hx => by
  have := h (theta_supp hx)
  rw [← theta_theta g] at this
  simpa [flip_flip] using theta_supp this

/-- The sign of the time direction: `θ ∂_μ f = ∓ ∂_μ θ f`, with minus for the time. -/
theorem theta_dt (μ : Fin 4) (f : Test) : theta (dt μ f) = (if μ = 0 then -1 else 1 : ℂ) • dt μ (theta f) := by
  ext x
  have hf : HasFDerivAt f (fderiv ℝ f (flip x)) (flipE x) := f.differentiableAt.hasFDerivAt
  have h1 : HasFDerivAt (theta f) ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp ((fderiv ℝ f (flip x)).comp (flipE : E4 →L[ℝ] E4))) x :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp x (hf.comp x flipE.hasFDerivAt)
  rw [theta_apply, dt_apply, SchwartzMap.smul_apply, dt_apply, h1.fderiv]
  change _ = _ • conj (fderiv ℝ f (flip x) (flip _))
  by_cases e : μ = 0
  · subst e
    have : flip (EuclideanSpace.single 0 (1 : ℝ)) = -EuclideanSpace.single 0 1 := by
      ext i; by_cases h : i = 0 <;> simp [flip, e0, h]; norm_num
    rw [this]; simp
  · have : flip (EuclideanSpace.single μ (1 : ℝ)) = EuclideanSpace.single μ 1 := by
      simp [flip, Ne.symm e]
    rw [this]; simp [e]

/-- A tuple with a smaller support in one slot is still ordered. -/
theorem ordered_mono {k : ℕ} {f : Fin k → Test} (hf : TimeOrdered f) (j : Fin k) {g : Test} (l : tsupport g ⊆ tsupport (f j)) :
    TimeOrdered (update f j g) := by
  have s : ∀ i, tsupport (update f j g i) ⊆ tsupport (f i) := fun i => by
    by_cases e : i = j
    · subst e; simpa using l
    · simp [e]
  exact ⟨fun i => (hf.1 i).of_isClosed_subset (isClosed_tsupport _) (s i),
    fun a b n x hx y hy => hf.2 a b n x (s a hx) y (s b hy)⟩

/-- The reflected tuple of test functions is ordered. -/
theorem ordered_theta {k : ℕ} {f : Fin k → Test} (hf : TimeOrdered f) : TimeOrdered fun i => theta (f i.rev) := by
  refine ⟨fun i => theta_compact (hf.1 _), fun i j l x hx y hy => ?_⟩
  have := hf.2 _ _ (Fin.rev_lt_rev.mpr l) _ (theta_supp hy) _ (theta_supp hx)
  rw [flip_zero, flip_zero] at this
  linarith

/-! ## Correlation functions on ordered tuples -/

theorem inj_open (k : ℕ) : IsOpen {x : Fin k → E4 | Injective x} := by
  have : {x : Fin k → E4 | Injective x} = ⋂ i, ⋂ j, {x | i ≠ j → x i ≠ x j} := by
    ext x; simp [Function.Injective, not_imp_not]
  rw [this]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
  by_cases e : i = j
  · simp [e]
  · simpa [e] using isOpen_ne_fun (continuous_apply i) (continuous_apply j)

/-- The product of the supports. -/
def supp {k : ℕ} (f : Fin k → Test) : Set (Fin k → E4) := Set.pi Set.univ fun j => tsupport (f j)

theorem supp_compact {k : ℕ} {f : Fin k → Test} (h : TimeOrdered f) : IsCompact (supp f) :=
  isCompact_univ_pi fun j => (h.1 j).isCompact

theorem supp_inj {k : ℕ} {f : Fin k → Test} (h : TimeOrdered f) {x : Fin k → E4} (hx : x ∈ supp f) : Injective x := by
  intro i j e
  by_contra n
  rcases lt_or_gt_of_ne n with l | l
  · have := h.2 _ _ l _ (hx i trivial) _ (hx j trivial); rw [e] at this; exact lt_irrefl _ this
  · have := h.2 _ _ l _ (hx j trivial) _ (hx i trivial); rw [e] at this; exact lt_irrefl _ this

theorem supp_out {k : ℕ} {f : Fin k → Test} {x : Fin k → E4} (hx : x ∉ supp f) : ∏ j, f j (x j) = 0 := by
  by_contra n
  exact hx fun j _ => subset_tsupport _ (Finset.prod_ne_zero_iff.1 n j (Finset.mem_univ j))

section kernel
variable {S : Schwinger} {G : Points} {o : Ops} (h : PointClauses S G o)
include h

/-- Labels that agree at different points give the same smeared function. -/
theorem S_congr {k : ℕ} {V V' : Fin k → Label} {f : Fin k → Test} (hf : TimeOrdered f)
    (e : ∀ x, Injective x → G k x V = G k x V') : S k V f = S k V' f := by
  rw [h.kernel k _ _ hf, h.kernel k _ _ hf]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ supp f
  · simp only [e x (supp_inj hf hx)]
  · simp only [supp_out hx, mul_zero]

/-- The smeared function as a linear map of the label in the slot `j`. -/
def slot {k : ℕ} (V : Fin k → Label) {f : Fin k → Test} (hf : TimeOrdered f) (j : Fin k) : Label →ₗ[ℂ] ℂ where
  toFun v := S k (update V j v) f
  map_add' v w := by
    simp only [h.kernel k _ _ hf]
    rw [← integral_add (kernel_integrable h _ hf) (kernel_integrable h _ hf)]
    congr 1; funext x
    rw [(G k x).map_update_add, add_mul]
  map_smul' c v := by
    simp only [h.kernel k _ _ hf, RingHom.id_apply]
    rw [smul_eq_mul, ← integral_const_mul]
    congr 1; funext x
    rw [(G k x).map_update_smul, smul_eq_mul, mul_assoc]

theorem slot_apply {k : ℕ} (V : Fin k → Label) {f : Fin k → Test} (hf : TimeOrdered f) (j : Fin k) (v : Label) :
    slot h V hf j v = S k (update V j v) f := rfl

/-- **Integration by parts**: `S(…, V_j on ∂_μ f_j, …) = -S(…, ∂_μ V_j on f_j, …)`, for every number of fields and every slot. -/
theorem S_dt (d : DerivativeClause G o) {k : ℕ} (V : Fin k → Label) {f : Fin k → Test} (hf : TimeOrdered f) (j : Fin k)
    (μ : Fin 4) : S k V (update f j (dt μ (f j))) = -S k (update V j (o.der μ (V j))) f := by
  have hf' := ordered_mono hf j (dt_supp μ (f j))
  rw [h.kernel k _ _ hf, h.kernel k _ _ hf']
  have ps (f : Fin k → Test) : ContDiff ℝ ∞ fun x : Fin k → E4 => ∏ j, f j (x j) :=
    contDiff_prod fun j _ => ((f j).smooth ⊤).comp (contDiff_apply ℝ E4 j)
  let v : Fin k → E4 := Pi.single j (EuclideanSpace.single μ (1 : ℝ))
  let u : (Fin k → E4) → ℂ := fun x => G k x V * ∏ i, f i (x i)
  have su : ContDiff ℝ ∞ u := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : Injective x
    · exact ((h.smooth k V).contDiffAt ((inj_open k).mem_nhds hx)).mul (ps f).contDiffAt
    · have : u =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [(supp_compact hf).isClosed.isOpen_compl.mem_nhds fun m => hx (supp_inj hf m)] with y hy
        simp only [u, supp_out hy, mul_zero]
      exact contDiffAt_const.congr_of_eventuallyEq this
  have cu : HasCompactSupport u := HasCompactSupport.intro (supp_compact hf) fun x hx => by
    simp only [u, supp_out hx, mul_zero]
  have z : ∫ x, fderiv ℝ u x v = 0 := by
    haveI : (volume : Measure (Fin k → E4)).IsAddHaarMeasure :=
      Measure.pi.isAddHaarMeasure (fun _ : Fin k => (volume : Measure E4))
    have c1 : Continuous fun x => fderiv ℝ u x v := (su.continuous_fderiv (by simp)).clm_apply continuous_const
    have i1 : Integrable (fun x => fderiv ℝ u x v) volume := c1.integrable_of_hasCompactSupport (cu.fderiv_apply (𝕜 := ℝ) v)
    have i2 : Integrable u volume := su.continuous.integrable_of_hasCompactSupport cu
    have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure (Fin k → E4)))
      (f := u) (g := fun _ => (1 : ℂ)) (v := v) (by simpa using i1) (by simp) (by simpa using i2)
      (su.differentiable (by simp)) (differentiable_const _)
    simpa using this.symm
  have e : ∀ x, fderiv ℝ u x v = G k x (update V j (o.der μ (V j))) * ∏ i, f i (x i) +
      G k x V * ∏ i, update f j (dt μ (f j)) i (x i) := by
    intro x
    by_cases hx : x ∈ supp f
    · have line : ∀ t : ℝ, x + t • v = update x j (x j + t • EuclideanSpace.single μ (1 : ℝ)) := fun t => by
        funext i
        by_cases e : i = j
        · subst e; simp [v]
        · simp [v, e]
      have h1 : HasDerivAt (fun t : ℝ => u (x + t • v)) (fderiv ℝ u x v) 0 := by
        have a : HasFDerivAt u (fderiv ℝ u x) (x + (0 : ℝ) • v) := by
          rw [zero_smul, add_zero]; exact (su.differentiable (by simp) x).hasFDerivAt
        have b : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
        exact a.comp_hasDerivAt 0 b
      have h2 := d k j V x μ (supp_inj hf hx)
      have h3 : HasDerivAt (fun t : ℝ => ∏ i, f i (update x j (x j + t • EuclideanSpace.single μ (1 : ℝ)) i))
          (∏ i, update f j (dt μ (f j)) i (x i)) 0 := by
        have p : ∀ t : ℝ, ∏ i, f i (update x j (x j + t • EuclideanSpace.single μ (1 : ℝ)) i) =
            f j (x j + t • EuclideanSpace.single μ (1 : ℝ)) * ∏ i ∈ Finset.univ.erase j, f i (x i) := fun t => by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), update_self]
          congr 1
          exact Finset.prod_congr rfl fun i hi => by rw [update_of_ne (Finset.ne_of_mem_erase hi)]
        have q : ∏ i, update f j (dt μ (f j)) i (x i) =
            dt μ (f j) (x j) * ∏ i ∈ Finset.univ.erase j, f i (x i) := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), update_self]
          congr 1
          exact Finset.prod_congr rfl fun i hi => by rw [update_of_ne (Finset.ne_of_mem_erase hi)]
        simp only [p]
        rw [q, dt_apply]
        refine HasDerivAt.mul_const ?_ _
        have a : HasFDerivAt (f j) (fderiv ℝ (f j) (x j)) (x j + (0 : ℝ) • EuclideanSpace.single μ (1 : ℝ)) := by
          rw [zero_smul, add_zero]; exact (f j).differentiableAt.hasFDerivAt
        have b : HasDerivAt (fun t : ℝ => x j + t • EuclideanSpace.single μ (1 : ℝ)) (EuclideanSpace.single μ (1 : ℝ)) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single μ (1 : ℝ))).const_add (x j)
        exact a.comp_hasDerivAt 0 b
      have h4 := h2.mul h3
      simp only [zero_smul, add_zero, update_eq_self] at h4
      refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)).unique h4
      simp only [u, line]
    · have hx' : x ∉ supp (update f j (dt μ (f j))) := fun m => hx fun i _ => by
        have := m i trivial
        by_cases e : i = j
        · subst e; simp only [update_self] at this; exact dt_supp μ _ this
        · simpa [e] using this
      have : u =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [(supp_compact hf).isClosed.isOpen_compl.mem_nhds hx] with y hy
        simp only [u, supp_out hy, mul_zero]
      rw [this.fderiv_eq, supp_out hx, supp_out hx']; simp
  simp only [e] at z
  rw [integral_add (kernel_integrable h _ hf) (kernel_integrable h _ hf')] at z
  linear_combination z

/-- `S_dt` for a list of derivatives: `S(…, V_j on ∂^l f_j, …) = (-1)^|l| S(…, ∂^l V_j on f_j, …)`. -/
theorem S_ders (d : DerivativeClause G o) {k : ℕ} (V : Fin k → Label) {f : Fin k → Test} (hf : TimeOrdered f) (j : Fin k)
    (l : List (Fin 4)) :
    S k V (update f j (dts l (f j))) = (-1) ^ l.length * S k (update V j (o.ders l (V j))) f := by
  induction l generalizing V with
  | nil => simp [dts, Ops.ders]
  | cons μ l ih =>
    have a := S_dt h d V (ordered_mono hf j (dts_supp l (f j))) j μ
    rw [update_self, update_idem] at a
    rw [dts, a, ih, update_self, update_idem, List.length_cons, Ops.ders, Module.End.mul_apply]
    ring

variable (rf : ReflectionClauses S G o)
include rf

/-- `V** = V` in every slot. -/
theorem S_star_star {k : ℕ} (V : Fin k → Label) {f : Fin k → Test} (hf : TimeOrdered f) :
    S k (fun i => o.star (o.star (V i))) f = S k V f := by
  have key (s : Finset (Fin k)) : S k (fun i => if i ∈ s then o.star (o.star (V i)) else V i) f = S k V f := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [← ih]
      refine S_congr h hf fun x hx => ?_
      set U : Fin k → Label := fun i => if i ∈ s then o.star (o.star (V i)) else V i with hU
      have e1 : (fun i => if i ∈ insert a s then o.star (o.star (V i)) else V i) = update U a (o.star (o.star (V a))) := by
        funext i
        by_cases e : i = a
        · subst e; simp
        · simp [hU, e]
      have e2 : U = update U a (V a) := by
        funext i
        by_cases e : i = a
        · subst e; simp [hU, ha]
        · simp [e]
      have := rf.star_star (V a) k a U x hx
      rw [(G k x).map_update_sub, sub_eq_zero] at this
      rw [e1, this, ← e2]
  simpa using key Finset.univ

omit h in
/-- The clause `real` for tuples: the reflected function is the complex conjugate. -/
theorem S_real {k : ℕ} (V : Fin k → Label) {f : Fin k → Test} (hf : TimeOrdered f) :
    S k (fun i => o.star (V i.rev)) (fun i => theta (f i.rev)) = conj (S k V f) := by
  have vf (V : Fin k → Label) (f : Fin k → Test) : val S (List.ofFn fun i => (V i, f i)) = S k V f := by
    have key : ∀ (l : Wd) (n : ℕ) (e : l.length = n) (V : Fin n → Label) (f : Fin n → Test),
        (∀ i : Fin l.length, l.get i = (V (i.cast e), f (i.cast e))) → val S l = S n V f := by
      rintro l n rfl V f e
      unfold val
      congr 1 <;> funext i <;> rw [e] <;> rfl
    exact key _ k (by simp) V f fun i => by simp; exact ⟨rfl, rfl⟩
  rw [← vf, ← vf]
  refine rf.real _ _ ⟨?_, ?_⟩ ?_
  · intro p hp
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp hp
    exact hf.1 i
  · rw [List.pairwise_ofFn]
    exact fun i j l => hf.2 i j l
  · unfold Reflected
    rw [List.forall₂_iff_get]
    refine ⟨by simp, fun i h1 h2 => ?_⟩
    simp only [List.length_ofFn] at h1
    have : k - 1 - i < k := by omega
    have e : Fin.rev ⟨k - 1 - i, this⟩ = ⟨i, h1⟩ := by ext; simp [Fin.val_rev]; omega
    simp only [List.get_eq_getElem, List.getElem_reverse, List.getElem_ofFn, List.length_ofFn, e]
    exact ⟨trivial, fun x => by rw [theta_apply, flip_flip]⟩

/-- An adjoint label on a reflected function, read from the other side. -/
theorem S_turn {k : ℕ} (V : Fin k → Label) (f : Fin k → Test) (j : Fin k) (w : Label) (g : Test)
    (hf : TimeOrdered (update f j (theta g))) :
    S k (update V j (o.star w)) (update f j (theta g)) =
      conj (S k (update (fun i => o.star (V i.rev)) j.rev w) (update (fun i => theta (f i.rev)) j.rev g)) := by
  have rv (i : Fin k) : i.rev = j ↔ i = j.rev := by rw [Fin.rev_eq_iff]
  have e2 : (fun i : Fin k => theta (update f j (theta g) i.rev)) = update (fun i => theta (f i.rev)) j.rev g := by
    funext i
    by_cases e : i = j.rev
    · subst e; rw [Fin.rev_rev, update_self, update_self, theta_theta]
    · have : i.rev ≠ j := fun h => e ((rv i).mp h)
      simp [e, this]
  have hf' := ordered_theta hf
  rw [e2] at hf'
  have a := S_real rf (update (fun i => o.star (V i.rev)) j.rev w) hf'
  rw [← a]
  have e3 : (fun i : Fin k => theta (update (fun i => theta (f i.rev)) j.rev g i.rev)) = update f j (theta g) := by
    funext i
    by_cases e : i = j
    · subst e; simp
    · have : i.rev ≠ j.rev := fun h => e (Fin.rev_injective h)
      simp [e, this, theta_theta]
  rw [e3]
  have e4 : (fun i : Fin k => o.star (update (fun i => o.star (V i.rev)) j.rev w i.rev)) =
      update (fun i => o.star (o.star (V i))) j (o.star w) := by
    funext i
    by_cases e : i = j
    · subst e; simp
    · have : i.rev ≠ j.rev := fun h => e (Fin.rev_injective h)
      simp [e, this]
  have e5 : (fun i => o.star (o.star (update V j (o.star w) i))) =
      update (fun i => o.star (o.star (V i))) j (o.star (o.star (o.star w))) := by
    funext i
    by_cases e : i = j
    · subst e; simp
    · simp [e]
  rw [e4, ← S_star_star h rf (update V j (o.star w)) hf, e5]
  refine S_congr h hf fun x hx => ?_
  have := rf.star_star (o.star w) k j (fun i => o.star (o.star (V i))) x hx
  rwa [(G k x).map_update_sub, sub_eq_zero] at this

/-- `S_ders` for the reflected field: `S(…, (∂^l w)* on θg, …) = (-1)^|l| S(…, w* on θ ∂^l g, …)`. There is no other sign, since `θ` acts after
the derivatives. The premises are `real` and `star_star` of `ReflectionClauses`; `Ops` has no rule for the adjoint of a derivative. -/
theorem S_star_ders (d : DerivativeClause G o) {k : ℕ} (V : Fin k → Label) (f : Fin k → Test) (j : Fin k) (w : Label) (g : Test)
    (hf : TimeOrdered (update f j (theta g))) (l : List (Fin 4)) :
    S k (update V j (o.star w)) (update f j (theta (dts l g))) =
      (-1) ^ l.length * S k (update V j (o.star (o.ders l w))) (update f j (theta g)) := by
  have hl : TimeOrdered (update f j (theta (dts l g))) := by
    have := ordered_mono hf j (g := theta (dts l g)) (by rw [update_self]; exact theta_mono (dts_supp l g))
    rwa [update_idem] at this
  have hg : TimeOrdered (update (fun i => theta (f i.rev)) j.rev g) := by
    have := ordered_theta hf
    convert this using 1
    funext i
    by_cases e : i = j.rev
    · subst e; rw [Fin.rev_rev, update_self, update_self, theta_theta]
    · have : i.rev ≠ j := fun h => e (Fin.rev_eq_iff.mp h)
      simp [e, this]
  have a := S_ders h d (update (fun i => o.star (V i.rev)) j.rev w) hg j.rev l
  rw [update_self, update_idem, update_self, update_idem] at a
  rw [S_turn h rf V f j w _ hl, S_turn h rf V f j _ g hf, a, map_mul, map_pow, map_neg, map_one]

omit rf in
/-- The rule for one factor `-1` or `1` on the test function. -/
theorem S_smul_test {k : ℕ} (V : Fin k → Label) (f : Fin k → Test) (j : Fin k) (g : Test) (c : ℂ)
    (hf : TimeOrdered (update f j g)) : S k V (update f j (c • g)) = c * S k V (update f j g) := by
  have hc : TimeOrdered (update f j (c • g)) := by
    have := ordered_mono hf j (g := c • g) (by
      rw [update_self]
      exact closure_mono fun x hx h0 => hx (by rw [SchwartzMap.smul_apply, h0, smul_zero]))
    rwa [update_idem] at this
  rw [h.kernel k _ _ hc, h.kernel k _ _ hf, ← integral_const_mul]
  congr 1; funext x
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), update_self, update_self,
    SchwartzMap.smul_apply, smul_eq_mul]
  have : ∏ i ∈ Finset.univ.erase j, update f j (c • g) i (x i) = ∏ i ∈ Finset.univ.erase j, update f j g i (x i) :=
    Finset.prod_congr rfl fun i hi => by rw [update_of_ne (Finset.ne_of_mem_erase hi), update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [this]; ring

/-- For comparison, the adjoint of a derivative: `(∂_μ w)* = ∂_μ w*` for a direction of space and `(∂₀ w)* = -∂₀ w*` for the time, in every
slot. Not used below. -/
theorem S_star_der (d : DerivativeClause G o) {k : ℕ} (V : Fin k → Label) {f : Fin k → Test} (hf : TimeOrdered f) (j : Fin k)
    (μ : Fin 4) (w : Label) :
    S k (update V j (o.star (o.der μ w))) f = (if μ = 0 then -1 else 1 : ℂ) * S k (update V j (o.der μ (o.star w))) f := by
  have e : update f j (theta (theta (f j))) = f := by rw [theta_theta, update_eq_self]
  have a := S_star_ders h rf d V f j w (theta (f j)) (by rwa [e]) [μ]
  have b := S_dt h d (update V j (o.star w)) hf j μ
  have hd := ordered_mono hf j (dt_supp μ (f j))
  rw [e] at a
  rw [update_self, update_idem] at b
  simp only [dts, Ops.ders, one_mul, List.length_singleton, pow_one] at a
  rw [theta_dt, theta_theta, S_smul_test h _ _ _ _ _ hd, b] at a
  linear_combination a

end kernel

/-! ## A sum over multi-indices as one label -/

theorem length_dirs (γ : Fin 4 → ℕ) : (dirs γ).length = order γ := by simp [dirs, order]; ring

theorem mem_multi_iff {n : ℕ} {γ : Fin 4 → ℕ} : γ ∈ multi n ↔ 2 * order γ ≤ n := by
  refine ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun μ => ?_, h⟩⟩
  unfold order at h
  rw [Finset.mem_range]
  fin_cases μ <;> simp <;> omega

theorem mem_multi {n : ℕ} {γ : Fin 4 → ℕ} (h : γ ∈ multi n) : 2 * order γ ≤ n := mem_multi_iff.mp h

theorem zero_multi (n : ℕ) : (0 : Fin 4 → ℕ) ∈ multi n := by simp [multi, order]

theorem Ops.ders_dim (o : Ops) : ∀ (l : List (Fin 4)) (n : ℕ), ∀ V ∈ Label.dim n, o.ders l V ∈ Label.dim (n + 2 * l.length)
  | [], n, V, hV => by simpa [Ops.ders] using hV
  | μ :: l, n, V, hV => by
    have := o.ders_dim l _ _ (o.der_dim μ n V hV)
    rwa [show n + 2 + 2 * l.length = n + 2 * (μ :: l).length by rw [List.length_cons]; ring] at this

/-- `V ↦ Σ_γ (-1)^|γ| ∂^γ (T_γ V)`: the field of the note as one label on `h`. -/
def oneLabel (o : Ops) {n : ℕ} (T : (γ : Fin 4 → ℕ) → Label.dim n →ₗ[ℂ] Label.dim (n - 2 * order γ)) : Label.dim n →ₗ[ℂ] Label.dim n :=
  LinearMap.codRestrict (Label.dim n)
    (∑ γ ∈ multi n, ((-1 : ℂ) ^ order γ) • (o.ders (dirs γ) ∘ₗ (Label.dim (n - 2 * order γ)).subtype ∘ₗ T γ)) fun V => by
      rw [LinearMap.sum_apply]
      refine Submodule.sum_mem _ fun γ hγ => Submodule.smul_mem _ _ ?_
      have := o.ders_dim (dirs γ) _ _ (T γ V).2
      rwa [length_dirs, Nat.sub_add_cancel (mem_multi hγ)] at this

theorem oneLabel_apply (o : Ops) {n : ℕ} (T : (γ : Fin 4 → ℕ) → Label.dim n →ₗ[ℂ] Label.dim (n - 2 * order γ)) (V : Label.dim n) :
    (oneLabel o T V : Label) = ∑ γ ∈ multi n, ((-1 : ℂ) ^ order γ) • o.ders (dirs γ) (T γ V) := by
  simp [oneLabel, LinearMap.sum_apply]

/-- The sizes agree: a derivative adds `2` to `k`, so `k/2 + |γ|` is half the dimension of the new label. -/
theorem CanonicalSizeLevel.one (o : Ops) {n : ℕ} {r : ℕ → ℝ} {T : ℕ → (γ : Fin 4 → ℕ) → Label.dim n →ₗ[ℂ] Label.dim (n - 2 * order γ)}
    (c : CanonicalSizeLevel r T) : CanonicalSize r fun q => oneLabel o (T q) := by
  obtain ⟨A, mem, sum, bd⟩ := c
  refine ⟨fun q K => ∑ γ ∈ multi n, if 2 * order γ ≤ K then ((-1 : ℂ) ^ order γ) • (o.ders (dirs γ) ∘ₗ A q γ (K - 2 * order γ)) else 0,
    fun q K V => ?_, fun q V => ?_, fun ε ε0 K V l => ?_⟩
  · rw [LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun γ _ => ?_
    split_ifs with hK
    · have := o.ders_dim (dirs γ) _ _ (mem q γ (K - 2 * order γ) V)
      rw [length_dirs, Nat.sub_add_cancel hK] at this
      exact Submodule.smul_mem _ _ this
    · exact Submodule.zero_mem _
  · rw [oneLabel_apply]
    simp only [LinearMap.sum_apply, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ hγ => ?_
    have hn := mem_multi hγ
    rw [show n + 1 = 2 * order γ + (n - 2 * order γ + 1) by omega, Finset.sum_range_add,
      Finset.sum_eq_zero fun K hK => by rw [if_neg (by have := Finset.mem_range.mp hK; omega), LinearMap.zero_apply, smul_zero],
      zero_add, sum q γ hγ, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [if_pos (Nat.le_add_right _ _), Nat.add_sub_cancel_left, map_smul, LinearMap.smul_apply, LinearMap.comp_apply, smul_comm]
    congr 4
    push_cast; ring
  · choose C hC using fun γ => bd ε ε0 γ (K - 2 * order γ) V (l ∘ₗ o.ders (dirs γ))
    refine ⟨∑ γ ∈ multi n, C γ, fun q => ?_⟩
    rw [LinearMap.sum_apply, map_sum, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun γ _ => ?_)
    split_ifs with hK
    · rw [LinearMap.smul_apply, map_smul, norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      exact hC γ q
    · rw [LinearMap.zero_apply, map_zero, norm_zero]
      exact (norm_nonneg _).trans (hC γ q)

theorem up0 {α : Type*} (a a' b : α) : update ![a, b] 0 a' = ![a', b] := by funext i; fin_cases i <;> simp
theorem up1 {α : Type*} (a b b' : α) : update ![a, b] 1 b' = ![a, b'] := by funext i; fin_cases i <;> simp

/-- A function and its reflection are ordered in time. -/
theorem theta_ordered {h h' : Test} (c : HasCompactSupport h) (p : ∀ x ∈ tsupport h, 0 < x 0) (l : tsupport h' ⊆ tsupport h) :
    TimeOrdered ![theta h, h'] := by
  refine pair_ordered (theta_compact c) (c.of_isClosed_subset (isClosed_tsupport _) l) fun x hx y hy => ?_
  have := p _ (theta_supp hx)
  rw [flip_zero] at this
  linarith [p y (l hy)]

/-- The two-point function of the fields of the note is the one of the labels `oneLabel`. -/
theorem two_level {S : Schwinger} {G : Points} {o : Ops} (pt : PointClauses S G o) (rf : ReflectionClauses S G o)
    (d : DerivativeClause G o) {n : ℕ} (T : (γ : Fin 4 → ℕ) → Label.dim n →ₗ[ℂ] Label.dim (n - 2 * order γ)) (W V : Label.dim n)
    {h : Test} (c : HasCompactSupport h) (p : ∀ x ∈ tsupport h, 0 < x 0) :
    S 2 ![o.star (oneLabel o T W), (oneLabel o T V : Label)] ![theta h, h] =
      ∑ γ' ∈ multi n, ∑ γ ∈ multi n, S 2 ![o.star (T γ' W), (T γ V : Label)] ![theta (pd γ' h), pd γ h] := by
  have hF := theta_ordered c p subset_rfl
  have s1 (a : Label) : S 2 ![a, (oneLabel o T V : Label)] ![theta h, h] =
      ∑ γ ∈ multi n, S 2 ![a, (T γ V : Label)] ![theta h, pd γ h] := by
    have e := slot_apply pt ![a, 0] hF 1 (oneLabel o T V)
    rw [up1] at e
    rw [← e, oneLabel_apply, map_sum]
    refine Finset.sum_congr rfl fun γ _ => ?_
    have := S_ders pt d ![a, (T γ V : Label)] hF 1 (dirs γ)
    rw [up1, up1, length_dirs] at this
    rw [map_smul, slot_apply, up1, smul_eq_mul]
    exact this.symm
  rw [s1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun γ _ => ?_
  have hG := theta_ordered c p (dts_supp (dirs γ) h)
  have e := slot_apply pt ![0, (T γ V : Label)] hG 0 (o.star (oneLabel o T W))
  rw [up0] at e
  change S 2 _ ![theta h, dts (dirs γ) h] = _
  rw [← e, oneLabel_apply, map_sum, map_sum]
  refine Finset.sum_congr rfl fun γ' _ => ?_
  have := S_star_ders pt rf d ![0, (T γ V : Label)] ![0, pd γ h] 0 (T γ' W) h (by rw [up0]; exact hG) (dirs γ')
  rw [up0, up0, up0, up0, length_dirs] at this
  rw [LinearMap.map_smulₛₗ, map_smul, slot_apply, up0, smul_eq_mul, map_pow, map_neg, map_one]
  exact this.symm

/-- **`FreeLimit` follows from the form of the note**, with `T q V = Σ_γ (-1)^|γ| ∂^γ (T q γ V)`. -/
theorem freeLimit_of_level {P : Programme} {E : Euclid P} (pt : PointFunctions P E) (d : Derivatives P E)
    (rf : ReflectionPositivity P E) (fl : FreeLimitLevel P E) : FreeLimit P E := by
  intro s n
  obtain ⟨r, T, m, g, h, Γ, r0, r1, size, hg, hh, lim, ker⟩ := fl s n
  refine ⟨r, fun q => oneLabel (E.o s) (T q), m, g, h, fun q a => theta (h q a), Γ, r0, r1, size.one (E.o s), hg,
    fun q a x => ⟨hh q a x, by rw [theta_apply, flip_flip, hh]⟩, fun V W => ?_, ker⟩
  refine (lim V W).congr fun q => Finset.sum_congr rfl fun a _ => ?_
  refine (two_level (pt s) (rf s) (d s) (T q) W V (scaled_compact (r0 q) (hh q a) (hg a).1) fun x hx => ?_).symm
  have := (hg a).2 _ (scaled_support (r0 q) (hh q a) x hx)
  simpa [r0 q] using this

/-- The converse: take only the component `γ = 0`. `PointFunctions` is used for one thing: the label `0` has the function `0`. -/
theorem level_of_freeLimit {P : Programme} {E : Euclid P} (pt : PointFunctions P E) (fl : FreeLimit P E) : FreeLimitLevel P E := by
  classical
  intro s n
  obtain ⟨r, T, m, g, h, h', Γ, r0, r1, ⟨A, mem, sum, bd⟩, hg, hh, lim, ker⟩ := fl s n
  let T' : ℕ → (γ : Fin 4 → ℕ) → Label.dim n →ₗ[ℂ] Label.dim (n - 2 * order γ) := fun q γ =>
    if e : γ = 0 then LinearMap.codRestrict _ ((Label.dim n).subtype ∘ₗ T q) fun V => by subst e; exact (T q V).2 else 0
  have t0 (q V) : (T' q 0 V : Label) = T q V := by simp [T']
  have t1 (q) (γ) (e : γ ≠ 0) (V) : (T' q γ V : Label) = 0 := by simp [T', e]
  have ht (q a) : theta (h q a) = h' q a := by
    ext x
    have h1 := (hh q a ((r q)⁻¹ • flip x)).2
    have h2 := (hh q a ((r q)⁻¹ • flip x)).1
    rw [smul_inv_smul₀ (r0 q).ne'] at h1 h2
    rw [flip_flip] at h1
    rw [theta_apply, h1, h2]
  refine ⟨r, T', m, g, h, Γ, r0, r1, ⟨fun q γ k => if γ = 0 then A q k else 0, ?_, ?_, ?_⟩, hg, fun q a x => (hh q a x).1,
    fun V W => ?_, ker⟩
  · intro q γ k V
    dsimp only
    split_ifs
    · exact mem q k V
    · exact Submodule.zero_mem _
  · intro q γ _ V
    by_cases e : γ = 0
    · subst e
      rw [t0, sum]
      simp [order]
    · rw [t1 q γ e]; simp [e]
  · intro ε ε0 γ k V l
    by_cases e : γ = 0
    · simpa [e] using bd ε ε0 k V l
    · exact ⟨0, fun q => by simp [e]⟩
  · refine (lim V W).congr fun q => Finset.sum_congr rfl fun a _ => ?_
    have c := scaled_compact (r0 q) (fun x => (hh q a x).1) (hg a).1
    have p : ∀ x ∈ tsupport (h q a), 0 < x 0 := fun x hx => by
      have := (hg a).2 _ (scaled_support (r0 q) (fun x => (hh q a x).1) x hx)
      simpa [r0 q] using this
    have ord (γ' γ : Fin 4 → ℕ) : TimeOrdered ![theta (pd γ' (h q a)), pd γ (h q a)] := by
      have := ordered_mono (theta_ordered c p (dts_supp (dirs γ) (h q a))) 0 (theta_mono (dts_supp (dirs γ') (h q a)))
      rwa [up0] at this
    have pd0 (f : Test) : pd 0 f = f := rfl
    rw [Finset.sum_eq_single_of_mem 0 (zero_multi n), Finset.sum_eq_single_of_mem 0 (zero_multi n), t0, t0, pd0, ht]
    · intro γ _ e
      have := slot_apply (pt s) ![(E.o s).star (T' q 0 W), 0] (ord 0 γ) 1 0
      rw [up1, map_zero] at this
      rw [t1 q γ e]; exact this.symm
    · intro γ' _ e
      refine Finset.sum_eq_zero fun γ _ => ?_
      have := slot_apply (pt s) ![0, (T' q γ V : Label)] (ord γ' γ) 0 0
      rw [up0, map_zero] at this
      rw [t1 q γ' e, map_zero]; exact this.symm

/-- With the other leaves the two forms are equivalent. -/
theorem freeLimit_iff {P : Programme} {E : Euclid P} (pt : PointFunctions P E) (d : Derivatives P E) (rf : ReflectionPositivity P E) :
    FreeLimit P E ↔ FreeLimitLevel P E := ⟨level_of_freeLimit pt, freeLimit_of_level pt d rf⟩

/-- The leaf has content: it bounds the number of null fields, as `FreeLimit` does. -/
theorem null_bound_level {P : Programme} {E : Euclid P} (pt : PointFunctions P E) (d : Derivatives P E)
    (rf : ReflectionPositivity P E) (fl : FreeLimitLevel P E) (s : Selection P.R) (n : ℕ) :
    finrank ℂ ↥(null (E.G s) ⊓ Label.dim n) ≤ finrank ℂ ↥(freeNull ⊓ Label.dim n) :=
  null_bound pt (freeLimit_of_level pt d rf fl) s n

end FieldNodes
end LatticeDag
