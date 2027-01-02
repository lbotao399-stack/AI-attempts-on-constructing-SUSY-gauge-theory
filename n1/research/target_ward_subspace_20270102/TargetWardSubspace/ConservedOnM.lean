import TargetWardSubspace.Common

/-!
# Row 17 (`laws.conserved`): `ConservedFromBreaking` restricted strictly to `M`

Answers all four points of the remark in `TargetReconstruction/Statements/Remaining.lean`:
1. `CurrentReadOnM` and `BreakingVanishesOnM` are asked **strictly beside outside words with
   `LabelsIn M`** (never all separated words).
2. `SmoothFieldsOnM` and `NearFieldsOnM` are asked **strictly for labels in `M`** (never all
   labels of `V` — addressing point 3 of `Remaining.lean`).
3. `conservedOnM_of_breaking_subseq` accepts a further subsequence `ψ' : ℕ → ℕ` of periods
   and `W`-adapted coefficients `(z, y)` and `(a, b, zz, yy)` (addressing point 2 of
   `Remaining.lean`).
4. `conservedFromPeriodsOnM` preserves `LabelsIn M` at every swap (assuming parity stability
   `∀ v ∈ M, o.par v ∈ M`) and allows vanishing period-level defects (`ConservedDefectVanishesOnM`),
   outputting the exact field `LowerLaws.conserved` / `LimitData.laws.conserved`:
   `∀ α, NullOn W M (∑ μ, (if μ = 3 then I else 1 : ℂ) • d μ (j (current z y μ α)))`.

**What remains open:** the finite-cutoff Step 25 breaking estimate `BreakingVanishesOnM`
and the renormalization reading `CurrentReadOnM` (for the lattice fields of `M`), as well as
`SmoothFieldsOnM`, `NearFieldsOnM`, and `hMpar`. Nothing here claims any of those unconditionally.
-/

namespace TargetWardSubspace
open Matrix Complex MeasureTheory Filter Paper TargetReconstruction
open scoped Topology SchwartzMap LineDeriv
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-! ## `M`-restricted statements -/

/-- `SmoothFields` restricted strictly to labels in `M`. -/
def SmoothFieldsOnM {o : Ops V} {N : ℕ → ℕ+} (F : ∀ n, SiteFields o (N n))
    (M : Submodule ℂ V) : Prop :=
  ∀ v ∈ M, ∀ᶠ n in atTop, ∀ x, Paper.Smooth ((F n).φ v x)

/-- `NearFields` restricted strictly to labels in `M`. -/
def NearFieldsOnM {o : Ops V} {N : ℕ → ℕ+} (F : ∀ n, SiteFields o (N n))
    (M : Submodule ℂ V) (d : ℝ) : Prop :=
  ∀ v ∈ M, ∀ ε > 0, ∀ᶠ n in atTop, ∀ (x y : Lattice (N n)),
    (∀ m : Fin 4 → ℤ,
      ε ≤ ‖position (d / N n) x - position (d / N n) y -
        d • (WithLp.toLp 2 fun μ => (m μ : ℝ) : Space)‖) →
    ∀ (b : ℝ) α U, variation b x α ((F n).φ v y) U = 0

/-- `CurrentRead` restricted strictly to outside words with `LabelsIn M`. -/
def CurrentReadOnM (o : Ops V) (d : ℝ) (c : SU2 → ℝ) (β : ℕ → ℝ) (N : ℕ → ℕ+)
    (F : ∀ n, SiteFields o (N n)) (M : Submodule ℂ V)
    (j : (Field → ℂ) →ₗ[ℂ] V) (z y : ℂ) (zz yy : ℕ → Fin 4 → ℂ) : Prop :=
  ∀ α μ (w : Word V) (f : Test),
    LabelsIn M w → Separate d (w ++ [(0, f)]) → Central d f →
    Tendsto (fun n => (F n).value d (β n) c (w ++ [(flow j z y α μ, f)]) -
      (F n).beside d (β n) c 4 w f fun x => SmearedWard.mixed (zz n α) (yy n α) x μ α)
      atTop (𝓝 0)

/-- `BreakingVanishes` restricted strictly to outside words with `LabelsIn M`. -/
def BreakingVanishesOnM (o : Ops V) (d : ℝ) {c : SU2 → ℝ} (hc : IsCutoff c) (β : ℕ → ℝ)
    (N : ℕ → ℕ+) (F : ∀ n, SiteFields o (N n)) (M : Submodule ℂ V)
    (a b zz yy : ℕ → Fin 4 → ℂ) : Prop :=
  ∀ α (w : Word V) (f : Test),
    LabelsIn M w → Separate d (w ++ [(0, f)]) → Central d f →
    Tendsto (fun n => (F n).beside d (β n) c 3 w f fun x =>
      SmearedWard.remainder (β n) (wilsonFamily (N n) (β n) hc)
        (a n α) (b n α) (zz n α) (yy n α) x α)
      atTop (𝓝 0)

/-- `ConservedAt` restricted strictly to outside words with `LabelsIn M`. -/
def ConservedAtOnM (d : ℝ) (M : Submodule ℂ V) (S : Word V → ℂ) (J : Fin 4 → V) : Prop :=
  ∀ (w : Word V) (f : Test),
    LabelsIn M w → Separate d (w ++ [(0, f)]) → Central d f →
    ∑ μ, S (w ++ [(J μ, ∂_{(EuclideanSpace.single μ 1 : Space)} f)]) = 0

/-- Vanishing period-level conservation defect restricted strictly to outside words with `LabelsIn M`. -/
def ConservedDefectVanishesOnM (p : ℕ → ℝ) (M : Submodule ℂ V)
    (S : ℕ → Word V → ℂ) (J : Fin 4 → V) : Prop :=
  ∀ (w : Word V) (f : Test),
    LabelsIn M w →
    (∀ᶠ m in atTop, Separate (p m) (w ++ [(0, f)]) ∧ Central (p m) f) →
    Tendsto (fun m => ∑ μ, S m (w ++ [(J μ, ∂_{(EuclideanSpace.single μ 1 : Space)} f)]))
      atTop (𝓝 0)

/-- Weakening projections from the full all-words hypotheses. -/
theorem SmoothFieldsOnM.of_smoothFields {o : Ops V} {N : ℕ → ℕ+}
    {F : ∀ n, SiteFields o (N n)} {M : Submodule ℂ V} (h : SmoothFields F) :
    SmoothFieldsOnM F M := fun v _ => h v

theorem NearFieldsOnM.of_nearFields {o : Ops V} {N : ℕ → ℕ+}
    {F : ∀ n, SiteFields o (N n)} {M : Submodule ℂ V} {d : ℝ} (h : NearFields F d) :
    NearFieldsOnM F M d := fun v _ => h v

theorem CurrentReadOnM.of_currentRead {o : Ops V} {d : ℝ} {c : SU2 → ℝ} {β : ℕ → ℝ}
    {N : ℕ → ℕ+} {F : ∀ n, SiteFields o (N n)} {M : Submodule ℂ V}
    {j : (Field → ℂ) →ₗ[ℂ] V} {z y : ℂ} {zz yy : ℕ → Fin 4 → ℂ}
    (h : CurrentRead o d c β N F j z y zz yy) :
    CurrentReadOnM o d c β N F M j z y zz yy :=
  fun α μ w f _ hs hc => h α μ w f hs hc

theorem BreakingVanishesOnM.of_breakingVanishes {o : Ops V} {d : ℝ} {c : SU2 → ℝ}
    {hc : IsCutoff c} {β : ℕ → ℝ} {N : ℕ → ℕ+} {F : ∀ n, SiteFields o (N n)}
    {M : Submodule ℂ V} {a b zz yy : ℕ → Fin 4 → ℂ}
    (h : BreakingVanishes o d hc β N F a b zz yy) :
    BreakingVanishesOnM o d hc β N F M a b zz yy :=
  fun α w f _ hs hc' => h α w f hs hc'

theorem currentReadOnMFromRows {o : Ops V} {j : (Field → ℂ) →ₗ[ℂ] V} {d : ℝ}
    {c : SU2 → ℝ} {β : ℕ → ℝ} {N : ℕ → ℕ+} {F : ∀ n, SiteFields o (N n)}
    {M : Submodule ℂ V} {Z : ℕ → Matrix Field Field ℂ} {z y : ℂ}
    {zz yy : ℕ → Fin 4 → ℂ}
    (hd : 0 < d) (hc : IsCutoff c) (hF : ∀ n, (F n).IsTarget (timed j) (Z n))
    (hr : ∀ n α, RowsRead (Z n) z y (zz n α) (yy n α) α) :
    CurrentReadOnM o d c β N F M j z y zz yy :=
  CurrentReadOnM.of_currentRead (currentReadFromRows V o j d c β N F Z z y zz yy hd hc hF hr)

theorem ConservedDefectVanishesOnM.of_eventually {p : ℕ → ℝ} {M : Submodule ℂ V}
    {S : ℕ → Word V → ℂ} {J : Fin 4 → V}
    (h : ∀ᶠ m in atTop, ConservedAtOnM (p m) M (S m) J) :
    ConservedDefectVanishesOnM p M S J := by
  intro w f hM hsep
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h, hsep] with m hm ⟨hs, hc⟩
  exact (hm w f hM hs hc).symm

/-! ## Step 1: `M`-only finite-cutoff reduction via `Paper.SmearedWard.tested` -/

private lemma quotientWeight_onM {a : ℝ} (ha : 0 < a) {μ : Fin 4} {f q : Test}
    (hq : IsQuotient a μ f q) {x y : Space}
    (hy : f y = f (x + a • EuclideanSpace.single μ 1)) :
    (a : ℂ)^3 * f y - (a : ℂ)^3 * f x = (a : ℂ)^4 * q x := by
  rw [hy, hq x, ← mul_sub, ← mul_assoc, pow_succ _ 3, mul_assoc _ (a : ℂ),
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr ha.ne'), mul_one]

private lemma noContact_onM {N : ℕ+} {d : ℝ} {f : Test}
    {O : GaugeField (N*2) → Grassmann N}
    (hO : Ward.Quiet (fun x => f (position (d / N) x) ≠ 0) O)
    (β : ℝ) (c : SU2 → ℝ) (a b : ℂ) (α : Fin 4) :
    ∑ x, ((d / N : ℝ) : ℂ)^3 * f (position (d / N) x) *
      SmearedWard.contact β c a b x α O = 0 := by
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases h : f (position (d / N) x) = 0
  · rw [h, mul_zero, zero_mul]
  have v : ∀ t, variation t x α O = fun _ => 0 :=
    fun t => funext (hO.zero x h t α)
  simp [SmearedWard.contact, v, expectation, latticeIntegral]

/-- Direct `M`-only `Quiet` construction avoiding any auxiliary `Ops M` instance. -/
private theorem quietAdd {N : ℕ+} {P : Lattice N → Prop} {A B : GaugeField (N*2) → Grassmann N}
    (h : Ward.Quiet P A) (k : Ward.Quiet P B) : Ward.Quiet P (fun U => A U + B U) := by
  refine ⟨h.smooth.add k.smooth, fun x hx t α U => ?_⟩
  have dl : ∀ e a, linkSlope e a (fun V => A V + B V) U =
      linkSlope e a A U + linkSlope e a B U := fun e a =>
    (h.smooth.add k.smooth).slope_eq ((h.smooth.slope e a U).add (k.smooth.slope e a U))
  calc _ = variation t x α A U + variation t x α B U := by
        simp only [variation, dl, add_mul, map_add, smul_add, Finset.sum_add_distrib]
        exact add_add_add_comm _ _ _ _
    _ = 0 := by rw [h.zero x hx, k.zero x hx, add_zero]

private theorem quietMul {N : ℕ+} {P : Lattice N → Prop} {A B : GaugeField (N*2) → Grassmann N}
    (h : Ward.Quiet P A) (k : Ward.Quiet P B) : Ward.Quiet P (fun U => A U * B U) :=
  ⟨h.smooth.mul k.smooth, fun x hx t α U => by
    rw [variation_mul h.smooth k.smooth, k.zero x hx, h.zero x hx, mul_zero, zero_mul, add_zero]⟩

private theorem quietSum {N : ℕ+} {P : Lattice N → Prop} {ι : Type} (s : Finset ι)
    (G : ι → GaugeField (N*2) → Grassmann N) (h : ∀ i, Ward.Quiet P (G i)) :
    Ward.Quiet P (fun U => ∑ i ∈ s, G i U) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨smooth_const _, fun x _ t α U => ?_⟩
    simp only [Finset.sum_empty, variation, linkSlope_const, zero_mul, map_zero, smul_zero,
      Finset.sum_const_zero, add_zero]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact quietAdd (h i) ih

set_option maxHeartbeats 600000 in
private theorem quietSmul {N : ℕ+} {P : Lattice N → Prop} {A : GaugeField (N*2) → Grassmann N}
    (h : Smooth A) (r : ℂ)
    (hz : ∀ x, P x → r ≠ 0 → ∀ t α U, variation t x α A U = 0) :
    Ward.Quiet P (fun U => r • A U) := by
  have hs : Smooth (fun U => r • A U) := h.map (r • LinearMap.id)
  refine ⟨hs, fun x hx t α U => ?_⟩
  have dl : ∀ e a, linkSlope e a (fun V => r • A V) U = r • linkSlope e a A U :=
    fun e a => hs.slope_eq ((h.slope e a U).map (r • LinearMap.id))
  calc _ = r • variation t x α A U := by
        simp only [variation, dl, map_smul, smul_mul_assoc, smul_add, Finset.smul_sum]
        exact congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun s _ =>
          Finset.sum_congr rfl fun a _ => smul_comm _ _ _)
    _ = 0 := by
        by_cases hr : r = 0
        · rw [hr, zero_smul]
        · rw [hz x hx hr, smul_zero]

private theorem wrappedFar_onM {d ε : ℝ} {g : Test} {X Y : Space}
    (h : ∀ z ∈ tsupport g, ∀ m : Fin 4 → ℤ,
      ε ≤ ‖z - X - d • (WithLp.toLp 2 fun μ => (m μ : ℝ) : Space)‖)
    (b : Bool) (hb : wrapped d b g Y ≠ 0) (m : Fin 4 → ℤ) :
    ε ≤ ‖X - Y - d • (WithLp.toLp 2 fun μ => (m μ : ℝ) : Space)‖ := by
  have hsome : ∃ k : Fin 4 → ℤ,
      g (Y + d • (WithLp.toLp 2 fun μ => (k μ : ℝ) : Space)) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hb
    unfold wrapped
    refine Eq.trans (tsum_congr ?_) (show (∑' _ : Fin 4 → ℤ, (0 : ℂ)) = 0 by simp)
    intro k; split <;> [exact hall k; rfl]
  obtain ⟨k, hk⟩ := hsome
  have eq : d • (WithLp.toLp 2 fun μ => ((k - m) μ : ℝ) : Space) =
      d • (WithLp.toLp 2 fun μ => (k μ : ℝ) : Space) -
      d • (WithLp.toLp 2 fun μ => (m μ : ℝ) : Space) := by
    ext μ; simp [mul_sub]
  have hh := h _ (subset_tsupport g hk) (k - m)
  rw [eq, show Y + d • (WithLp.toLp 2 fun μ => (k μ : ℝ) : Space) - X -
      (d • (WithLp.toLp 2 fun μ => (k μ : ℝ) : Space) -
       d • (WithLp.toLp 2 fun μ => (m μ : ℝ) : Space)) =
      -(X - Y - d • (WithLp.toLp 2 fun μ => (m μ : ℝ) : Space)) by abel, norm_neg] at hh
  exact hh

/-- `Quiet` for a word whose labels lie in `M`, requiring `SmoothFieldsOnM`, `NearFieldsOnM`,
and parity stability `hMpar : ∀ v ∈ M, o.par v ∈ M`. -/
private theorem quietWordOnM {o : Ops V} {d : ℝ} {N : ℕ → ℕ+}
    {F : ∀ n, SiteFields o (N n)} {M : Submodule ℂ V}
    (hMpar : ∀ v ∈ M, o.par v ∈ M)
    (hs : SmoothFieldsOnM F M) (hn : NearFieldsOnM F M d)
    {w : Word V} {f : Test} (hM : LabelsIn M w) (hw : Separate d (w ++ [(0, f)])) :
    ∀ᶠ n in atTop, Ward.Quiet (fun x => f (position (d / N n) x) ≠ 0)
      (fun U => (w.map fun e => (F n).smeared d e.1 e.2 U).prod) := by
  obtain ⟨ε, hε, hcomp, hp⟩ := hw
  have hc := (List.pairwise_append.mp hp).2.2
  have hsingle : ∀ e ∈ w, ∀ᶠ n in atTop,
      Ward.Quiet (fun x => f (position (d / N n) x) ≠ 0) ((F n).smeared d e.1 e.2) := by
    intro e he
    have heM : e.1 ∈ M := hM e he
    have hpeM : o.par e.1 ∈ M := hMpar e.1 heM
    have hc' := hc e he (0, f) (by simp)
    filter_upwards [hs e.1 heM, hs (o.par e.1) hpeM,
      hn e.1 heM ε hε, hn (o.par e.1) hpeM ε hε] with n h₁ h₂ k₁ k₂
    change Ward.Quiet _ (fun U => ∑ y : Lattice (N n), ((d / N n : ℝ) : ℂ)^4 •
      (wrapped d true e.2 (position (d / N n) y) • (F n).φ e.1 y U +
       wrapped d false e.2 (position (d / N n) y) • (F n).φ (o.par e.1) y U))
    refine quietSum Finset.univ _ fun y => ?_
    have far (x : Lattice (N n)) (hx : f (position (d / N n) x) ≠ 0)
        (b : Bool) (hb : wrapped d b e.2 (position (d / N n) y) ≠ 0) :=
      wrappedFar_onM (fun z hz m => hc' z hz _ (subset_tsupport f hx) m) b hb
    have u := quietSmul (h₁ y) (wrapped d true e.2 (position (d / N n) y))
      (fun x hx hb => k₁ x y (far x hx true hb))
    have v := quietSmul (h₂ y) (wrapped d false e.2 (position (d / N n) y))
      (fun x hx hb => k₂ x y (far x hx false hb))
    exact quietSmul (u.smooth.add v.smooth) _ (fun x hx _ => (quietAdd u v).zero x hx)
  have hall : ∀ᶠ n in atTop, ∀ e ∈ w,
      Ward.Quiet (fun x => f (position (d / N n) x) ≠ 0) ((F n).smeared d e.1 e.2) := by
    have hrec : ∀ l : Word V, (∀ e ∈ l, ∀ᶠ n in atTop,
        Ward.Quiet (fun x => f (position (d / N n) x) ≠ 0) ((F n).smeared d e.1 e.2)) →
        ∀ᶠ n in atTop, ∀ e ∈ l,
          Ward.Quiet (fun x => f (position (d / N n) x) ≠ 0) ((F n).smeared d e.1 e.2) := by
      intro l hl
      induction l with
      | nil => exact Eventually.of_forall fun _ _ h => by simp at h
      | cons a l ih =>
        filter_upwards [hl a (by simp), ih (fun e he => hl e (by simp [he]))] with n ha hl' e he
        rcases List.mem_cons.mp he with rfl | he'
        · exact ha
        · exact hl' e he'
    exact hrec w hsingle
  filter_upwards [hall] with n hn'
  clear hsingle hall hc hp hcomp hM
  induction w with
  | nil =>
    refine ⟨smooth_const _, fun x _ t α U => ?_⟩
    simp only [List.map_nil, List.prod_nil, variation, linkSlope_const, zero_mul,
      Paper.deriv_one, smul_zero, Finset.sum_const_zero, add_zero]
  | cons a l ih =>
    exact quietMul (hn' a (by simp)) (ih fun e he => hn' e (by simp [he]))

/-- Finite-cutoff tested Ward identity restricted strictly to outside words `w` with `LabelsIn M`
and requiring `SmoothFieldsOnM`, `NearFieldsOnM` only on `M`. -/
theorem finiteStepOnM
    (o : Ops V) (d : ℝ) (c : SU2 → ℝ) (hc : IsCutoff c) (β : ℕ → ℝ) (N : ℕ → ℕ+)
    (F : ∀ n, SiteFields o (N n)) (M : Submodule ℂ V)
    (hMpar : ∀ v ∈ M, o.par v ∈ M)
    (a b zz yy : ℕ → Fin 4 → ℂ)
    (hd : 0 < d) (hN : Tendsto (fun n => (N n : ℝ)) atTop atTop)
    (hs : SmoothFieldsOnM F M) (hn : NearFieldsOnM F M d)
    (α : Fin 4) (w : Word V) (f : Test) (q : ℕ → Fin 4 → Test)
    (hM : LabelsIn M w) (hw : Separate d (w ++ [(0, f)])) (hf : Central d f)
    (hq : ∀ n μ, IsQuotient (d / N n) μ f (q n μ)) :
    ∀ᶠ n in atTop,
      (F n).beside d (β n) c 3 w f (fun x =>
        SmearedWard.remainder (β n) (wilsonFamily (N n) (β n) hc)
          (a n α) (b n α) (zz n α) (yy n α) x α) =
      ∑ μ, (F n).beside d (β n) c 4 w (q n μ) (fun x =>
        SmearedWard.mixed (zz n α) (yy n α) x μ α) := by
  obtain ⟨δ, hδ, _, _, htest⟩ := Ward.supportRoom hw hf
  filter_upwards [quietWordOnM hMpar hs hn hM hw, (hN.const_div_atTop d).eventually (gt_mem_nhds hδ)]
    with n hO hsmall
  have ha : 0 < d / (N n : ℝ) := div_pos hd (by positivity)
  let u := fun x : Lattice (N n) => ((d / N n : ℝ) : ℂ)^3 * f (position (d / N n) x)
  have hi := SmearedWard.tested (β n) hc (a n α) (b n α) (zz n α) (yy n α) α hO.smooth u
  rw [noContact_onM hO, zero_add] at hi
  refine hi.trans (Finset.sum_congr rfl fun μ _ => ?_)
  have ht := (htest _ (Ward.forward_support (f := f) ha (le_of_lt hsmall) μ)).1
  refine Finset.sum_congr rfl fun x _ => ?_
  exact congrArg (· * _) (quotientWeight_onM ha (hq n μ) (Ward.stepValue hd hf μ ht x))

/-- **Row 17, Step 1 (one period):** `ConservedFromBreaking` restricted strictly to `M`.
Only words `w` with `LabelsIn M w` appear in `CurrentReadOnM` and `BreakingVanishesOnM`,
and `SmoothFieldsOnM`/`NearFieldsOnM` are asked only for labels in `M`. -/
theorem conservedFromBreakingOnM
    (o : Ops V) (j : (Field → ℂ) →ₗ[ℂ] V) (d : ℝ) (c : SU2 → ℝ) (hc : IsCutoff c)
    (β : ℕ → ℝ) (N : ℕ → ℕ+) (F : ∀ n, SiteFields o (N n)) (M : Submodule ℂ V)
    (hMpar : ∀ v ∈ M, o.par v ∈ M)
    (S : Word V → ℂ) (z y : ℂ) (a b zz yy : ℕ → Fin 4 → ℂ)
    (hd : 0 < d) (hN : Tendsto (fun n => (N n : ℝ)) atTop atTop)
    (hS : ∀ α μ w u, LabelsIn M w → Separate d (w ++ [(flow j z y α μ, u)]) → Central d u →
      Tendsto (fun n => (F n).value d (β n) c (w ++ [(flow j z y α μ, u)]))
        atTop (𝓝 (S (w ++ [(flow j z y α μ, u)]))))
    (hs : SmoothFieldsOnM F M) (hn : NearFieldsOnM F M d)
    (hr : CurrentReadOnM o d c β N F M j z y zz yy)
    (hb : BreakingVanishesOnM o d hc β N F M a b zz yy) :
    ∀ α, ConservedAtOnM d M S (flow j z y α) := by
  intro α w f hM hw hf
  let Δ := fun n => d / (N n : ℝ)
  let q := fun n μ => quotientTest f (Δ n) μ
  have hq : ∀ n μ, IsQuotient (Δ n) μ f (q n μ) := fun n μ => quotientTest_spec _ _ _
  have hi := finiteStepOnM o d c hc β N F M hMpar a b zz yy hd hN hs hn α w f q hM hw hf hq
  refine tendsto_nhds_unique_of_eventuallyEq ?_ (hb α w f hM hw hf) (Filter.EventuallyEq.symm hi)
  obtain ⟨δ, _, hk, hu, htest⟩ := Ward.supportRoom hw hf
  apply tendsto_finsetSum
  intro μ _
  let X := fun n (x : Lattice (N n)) => SmearedWard.mixed (zz n α) (yy n α) x μ α
  let L := fun n => insertion (F n) d (β n) c w (X n)
  let J := flow j z y α μ
  have hlim (u : Test) (hu' : tsupport u ⊆ Metric.cthickening δ (tsupport f)) :
      Tendsto (fun n => L n u) atTop (𝓝 (S (w ++ [(J, u)]))) := by
    obtain ⟨hcu, hsu⟩ := htest u hu'
    have ht := (hS α μ w u hM (hsu J) hcu).sub (hr α μ w u hM (hsu 0) hcu)
    simp only [sub_zero, sub_sub_cancel] at ht
    simpa only [L, insertion_apply] using ht
  have ht := quotient_limit L (fun u => S (w ++ [(J, u)])) _ f μ Δ hk hu hlim
    (fun n => div_pos hd (by positivity)) (hN.const_div_atTop d)
  simpa only [L, insertion_apply, q] using ht

/-! ## Step 2: `M`-only passage from periods to `LowerLaws.conserved` -/

/-- `WardPeriods.at_slot` restricted strictly to words `u ++ w` with `LabelsIn M (u ++ w)`.
Every parity split preserves `LabelsIn M` thanks to `hMpar : ∀ v ∈ M, o.par v ∈ M`. -/
theorem at_slot_onM_tendsto {o : Ops V} {p : ℕ → ℝ} {S : ℕ → Word V → ℂ}
    {M : Submodule ℂ V} {J : Fin 4 → V}
    (hp : PeriodicLaws o p S) (hMpar : ∀ v ∈ M, o.par v ∈ M)
    (odd : ∀ μ, o.par (J μ) = -J μ)
    (hdef : ConservedDefectVanishesOnM p M S J)
    (u w : Word V) (f : Test) (hM : LabelsIn M (u ++ w))
    (hsep : ∀ᶠ m in atTop, ∃ δ > 0, Periodic.Nice (p m) δ (u ++ (0, f) :: w)) :
    Tendsto (fun m => ∑ μ, S m (u ++ (J μ, ∂_{(EuclideanSpace.single μ 1 : Space)} f) :: w))
      atTop (𝓝 0) := by
  have hpartM : ∀ b (v : V), v ∈ M → Periodic.WordN.part o b v ∈ M := by
    intro b v hv
    cases b
    · simpa [Periodic.WordN.part] using M.smul_mem _ (M.add_mem hv (hMpar v hv))
    · simpa [Periodic.WordN.part, sub_eq_add_neg] using M.smul_mem _ (M.sub_mem hv (hMpar v hv))
  induction w generalizing u with
  | nil =>
    have hMu : LabelsIn M u := by simpa using hM
    refine hdef u f hMu ?_
    filter_upwards [hsep] with m ⟨δ, hd, hw⟩
    refine ⟨Periodic.WordN.sep hd hw, fun x hx μ => ?_⟩
    exact (hw.inside (0, f) (by simp) x hx μ).trans_lt (sub_lt_self _ hd)
  | cons e w ih =>
    rcases e with ⟨v, g⟩
    have hMu : LabelsIn M u := (labelsIn_append_iff M u ((v, g) :: w)).mp hM |>.1
    have hvM : v ∈ M := ((labelsIn_cons M (v, g) w).mp
      ((labelsIn_append_iff M u ((v, g) :: w)).mp hM).2).1
    have hwM : LabelsIn M w := ((labelsIn_cons M (v, g) w).mp
      ((labelsIn_append_iff M u ((v, g) :: w)).mp hM).2).2
    have swapped (a : V) : ∀ᶠ m in atTop,
        ∃ δ > 0, Periodic.Nice (p m) δ ((u ++ [(a, g)]) ++ (0, f) :: w) := by
      filter_upwards [hsep] with m ⟨δ, hd, hw⟩
      refine ⟨δ, hd, ?_⟩
      have h1 := Periodic.WordN.nice_perm hw ((List.Perm.swap (v, g) (0, f) w).append_left u)
      have h2 := Periodic.WordN.nice_slot (b := (a, g)) h1 Set.Subset.rfl
      simpa only [List.append_assoc, List.singleton_append] using h2
    have zero (a : V) (haM : a ∈ M) :
        Tendsto (fun m => ∑ μ, S m (u ++ (a, g) :: (J μ, ∂_{(EuclideanSpace.single μ 1 : Space)} f) :: w))
          atTop (𝓝 0) := by
      have hM' : LabelsIn M ((u ++ [(a, g)]) ++ w) := by
        refine (labelsIn_append_iff M _ _).mpr ⟨?_, hwM⟩
        exact (labelsIn_append_iff M _ _).mpr ⟨hMu, by simp [LabelsIn, haM]⟩
      simpa using ih (u ++ [(a, g)]) hM' (swapped a)
    have step (a : V) (haM : a ∈ M) (ha : Periodic.WordN.Homog o a) :
        Tendsto (fun m => ∑ μ, S m (u ++ (J μ, ∂_{(EuclideanSpace.single μ 1 : Space)} f) :: (a, g) :: w))
          atTop (𝓝 0) := by
      have right_sep : ∀ᶠ m in atTop, ∀ μ : Fin 4,
          Separate (p m) (u ++ (a, g) :: (J μ, ∂_{(EuclideanSpace.single μ 1 : Space)} f) :: w) := by
        filter_upwards [swapped a] with m ⟨δ, hd, hs'⟩ μ
        have hs'' : Periodic.Nice (p m) δ ((u ++ [(a, g)]) ++ (0, f) :: w) := hs'
        have hr := Periodic.WordN.nice_slot (b := (J μ, ∂_{(EuclideanSpace.single μ 1 : Space)} f))
          hs'' (SchwartzMap.tsupport_lineDerivOp_subset _ _)
        exact Periodic.WordN.sep hd (by simpa only [List.append_assoc, List.singleton_append] using hr)
      rcases ha with he | he
      · refine (zero a haM).congr' ?_
        filter_upwards [right_sep] with m hm
        exact Finset.sum_congr rfl fun μ _ => (hp.even m u w (a, g) (J μ, _) (hm μ) he).symm
      · have hneg := (zero a haM).neg
        rw [neg_zero] at hneg
        refine hneg.congr' ?_
        filter_upwards [right_sep] with m hm
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun μ _ => (hp.odd m u w (a, g) (J μ, _) (hm μ) he (odd μ)).symm
    have hsplit : ∀ᶠ m in atTop,
        ∑ μ, S m (u ++ (J μ, ∂_{(EuclideanSpace.single μ 1 : Space)} f) :: (v, g) :: w) =
        ∑ μ, S m (u ++ (J μ, ∂_{(EuclideanSpace.single μ 1 : Space)} f) :: (Periodic.WordN.part o false v, g) :: w) +
        ∑ μ, S m (u ++ (J μ, ∂_{(EuclideanSpace.single μ 1 : Space)} f) :: (Periodic.WordN.part o true v, g) :: w) := by
      filter_upwards [hsep] with m ⟨δ, hd, hw⟩
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun μ _ => ?_
      let e' := (J μ, ∂_{(EuclideanSpace.single μ 1 : Space)} f)
      have hs : Separate (p m) ((u ++ [e']) ++ (v, g) :: w) := by
        simpa [e'] using Periodic.WordN.sep hd
          (Periodic.WordN.nice_slot (b := e') hw (SchwartzMap.tsupport_lineDerivOp_subset _ _))
      have eq := hp.linear_label m (u ++ [e']) w 1
        (Periodic.WordN.part o false v) (Periodic.WordN.part o true v) g
        (Periodic.WordN.sep_label hs)
      rw [one_smul, Periodic.WordN.parts, one_mul] at eq
      simpa only [e', List.append_assoc, List.singleton_append] using eq
    have hsum := (step _ (hpartM false v hvM) (Periodic.WordN.homog_part o false v)).add
      (step _ (hpartM true v hvM) (Periodic.WordN.homog_part o true v))
    rw [add_zero] at hsum
    exact hsum.congr' (hsplit.mono fun _ h => h.symm)

/-- **Row 17, Step 2 (periods to `NullOn W M`):** exact `M`-only analogue of
`ConservedFromPeriods`, accepting vanishing period-level defects.
Its conclusion matches `TargetReconstruction.LowerLaws.conserved` verbatim. -/
theorem conservedFromPeriodsOnM
    (o : Ops V) (o' : Ops (Field → ℂ)) (j : (Field → ℂ) →ₗ[ℂ] V)
    (p : ℕ → ℝ) (S : ℕ → Word V → ℂ) (W : Word V → ℂ) (M : Submodule ℂ V)
    (D : Fin 4 → V →ₗ[ℂ] V) (z y : ℂ)
    (hp : PeriodicLaws o p S) (hw : WordLaws W S) (hl : TargetLabels o o' j)
    (hMpar : ∀ v ∈ M, o.par v ∈ M)
    (hd : ∀ μ v k (i : Fin k) (u : Fin k → V) x, Function.Injective x →
      HasDerivAt (fun t : ℝ => pointsOf W k
        (Function.update x i (x i + t • EuclideanSpace.single μ 1))
        (Function.update u i v)) (pointsOf W k x (Function.update u i (D μ v))) 0)
    (hdef : ∀ α, ConservedDefectVanishesOnM p M S (flow j z y α)) :
    ∀ α, NullOn W M (∑ μ, (if μ = 3 then I else 1 : ℂ) • D μ (j (current z y μ α))) := by
  obtain ⟨hs, hv⟩ := pointsFromWords V o W p S hp hw
  intro α u u' f hM hdisj
  let w0 : Word V := u ++ (0, f) :: u'
  let k := w0.length
  let i : Fin k := ⟨u.length, by dsimp only [k, w0]; rw [List.length_append, List.length_cons]; omega⟩
  let J := flow j z y α
  have hodd : ∀ μ, o.par (J μ) = -J μ := WardPeriods.flow_odd hl z y α
  have hdisj0 : Disjoined w0 := disjoined_update_label hdisj
  let lbl : Fin k → V := fun r => (w0.get r).1
  let tst : Fin k → Test := fun r => (w0.get r).2
  obtain ⟨hlbl_i, htst_i, hw_eq⟩ := slot_word_repr u u' 0 f
  change lbl i = 0 at hlbl_i
  change tst i = f at htst_i
  change ∀ (a : V) (g : Test),
    Words.word (Function.update lbl i a) (Function.update tst i g) = u ++ (a, g) :: u' at hw_eq
  have hword0 : Words.word lbl tst = u ++ (0, f) :: u' := by
    have := hw_eq (lbl i) (tst i)
    rw [Function.update_eq_self, Function.update_eq_self] at this
    simpa only [hlbl_i, htst_i] using this
  have hdisj_w : Disjoined (Words.word lbl tst) := hword0.symm ▸ hdisj0
  have hW_eq : W (u ++ (∑ μ, (if μ = 3 then I else 1 : ℂ) • D μ (j (TargetReconstruction.current z y μ α)), f) :: u') =
      -∑ μ, W (u ++ (J μ, ∂_{(EuclideanSpace.single μ 1 : Space)} f) :: u') := by
    have hsum_eq : ∑ μ, (if μ = 3 then I else 1 : ℂ) • D μ (j (TargetReconstruction.current z y μ α)) =
        ∑ μ, D μ (J μ) :=
      Finset.sum_congr rfl fun μ _ => by by_cases hμ : μ = 3 <;> simp [J, flow, hμ, map_smul]
    have hlhs : W (u ++ (∑ μ, D μ (J μ), f) :: u') =
        value (pointsOf W) (Words.word (Function.update lbl i (∑ μ, D μ (J μ))) tst) := by
      have h := hw_eq (∑ μ, D μ (J μ)) (tst i)
      rw [Function.update_eq_self, htst_i] at h
      rw [hv _ (disjoined_update_label (v' := ∑ μ, D μ (J μ)) hdisj0), ← h]
    rw [hsum_eq, hlhs, WardPeriods.value_sum hs hdisj_w i (fun μ => D μ (J μ))]
    have hibp (μ : Fin 4) := WardPeriods.parts_word hs hdisj_w i
      (EuclideanSpace.single μ 1 : Space)
      (Function.update lbl i (J μ))
      (Function.update lbl i (D μ (J μ)))
      (hd μ (J μ) k i lbl)
    simp_rw [hibp, ← Finset.sum_neg_distrib]
    congr 1
    funext μ
    have hdi : Disjoined (u ++ (J μ, ∂_{(EuclideanSpace.single μ 1 : Space)} f) :: u') :=
      disjoined_update_test (v' := J μ) hdisj0 (SchwartzMap.tsupport_lineDerivOp_subset _ _)
    have hrhs : W (u ++ (J μ, ∂_{(EuclideanSpace.single μ 1 : Space)} f) :: u') =
        value (pointsOf W) (Words.word (Function.update lbl i (J μ))
          (Function.update tst i (∂_{(EuclideanSpace.single μ 1 : Space)} f))) := by
      rw [hv _ hdi, ← hw_eq (J μ) _]
    rw [hrhs, htst_i]
  rw [hW_eq, neg_eq_zero]
  have hlim : Tendsto (fun m => ∑ μ, S m (u ++ (J μ, ∂_{(EuclideanSpace.single μ 1 : Space)} f) :: u'))
      atTop (𝓝 (∑ μ, W (u ++ (J μ, ∂_{(EuclideanSpace.single μ 1 : Space)} f) :: u'))) :=
    tendsto_finsetSum Finset.univ fun μ _ =>
      hw.limit _ (disjoined_update_test (v' := J μ) hdisj0 (SchwartzMap.tsupport_lineDerivOp_subset _ _))
  have hnice : ∀ᶠ m in atTop, ∃ δ > 0, Periodic.Nice (p m) δ (u ++ (0, f) :: u') := by
    have hnorm_all : ∃ C : ℝ, 0 ≤ C ∧ ∀ e ∈ w0, ∀ x ∈ tsupport e.2, ‖x‖ ≤ C := by
      have hrec : ∀ (l : Word V), Disjoined l →
          ∃ C : ℝ, 0 ≤ C ∧ ∀ e ∈ l, ∀ x ∈ tsupport e.2, ‖x‖ ≤ C := by
        intro l hl
        induction l with
        | nil => exact ⟨0, le_rfl, fun _ h => by simp at h⟩
        | cons a l ih =>
          obtain ⟨c1, hc1, h1⟩ := ih ⟨fun e he => hl.1 e (by simp [he]), hl.2.tail⟩
          obtain ⟨c2, h2⟩ := (hl.1 a (by simp)).isBounded.exists_norm_le
          refine ⟨max c1 (max c2 0), le_trans hc1 (le_max_left _ _), fun e he x hx => ?_⟩
          rcases List.mem_cons.mp he with rfl | he'
          · exact (h2 x hx).trans ((le_max_left c2 0).trans (le_max_right _ _))
          · exact (h1 e he' x hx).trans (le_max_left _ _)
      exact hrec w0 hdisj0
    obtain ⟨C, hC0, hC⟩ := hnorm_all
    filter_upwards [disjoined_eventually_separate hp.periods hdisj0,
      hp.periods.eventually_ge_atTop (2 * (C + 1))] with m ⟨⟨ε, hε, _, hpair⟩, _⟩ hm
    refine ⟨min ε 1, lt_min hε one_pos, ?_, ?_⟩
    · intro e he x hx μ
      have hxμ : |x μ| ≤ C := by
        rw [← Real.norm_eq_abs]
        exact (PiLp.norm_apply_le x μ).trans (hC e he x hx)
      have h1 : min ε 1 ≤ 1 := min_le_right ε 1
      linarith
    · exact hpair.imp fun h x hx y hy => by
        have h0 := h x hx y hy 0
        have hz : (WithLp.toLp 2 fun _ : Fin 4 => (0 : ℝ) : Space) = 0 := rfl
        simp only [Pi.zero_apply, Int.cast_zero, hz, smul_zero, sub_zero] at h0
        exact (min_le_left ε 1).trans h0
  exact tendsto_nhds_unique hlim (at_slot_onM_tendsto hp hMpar hodd (hdef α) u u' f hM hnice)

/-- Pull `PeriodicLaws` along any strictly monotone subsequence of periods. -/
theorem periodicLaws_comp_subseq {o : Ops V} {p : ℕ → ℝ} {S : ℕ → Word V → ℂ}
    (hp : PeriodicLaws o p S) {t : ℕ → ℕ} (ht : StrictMono t) :
    PeriodicLaws o (p ∘ t) (S ∘ t) where
  periods := hp.periods.comp ht.tendsto_atTop
  cells := by
    obtain ⟨ℓ, hℓ, hev⟩ := hp.cells
    exact ⟨ℓ, hℓ, ht.tendsto_atTop.eventually hev⟩
  empty i := hp.empty (t i)
  linear_label i := hp.linear_label (t i)
  linear_test i := hp.linear_test (t i)
  even i := hp.even (t i)
  odd i := hp.odd (t i)
  seam i := hp.seam (t i)
  translation i := hp.translation (t i)
  rotation i := hp.rotation (t i)
  positive i := hp.positive (t i)
  star_star i := hp.star_star (t i)
  star_rot i := hp.star_rot (t i)
  many A := by
    obtain ⟨C, K, j, hev⟩ := hp.many A
    exact ⟨C, K, j, ht.tendsto_atTop.eventually hev⟩

/-- **Row 17, end-to-end (`LimitData.laws.conserved`):** combines `conservedFromBreakingOnM`
and `conservedFromPeriodsOnM` along an optional further subsequence `t : ℕ → ℕ` of periods
(so the coefficients `z, y, a, b, zz, yy` may be adapted after `W` is chosen, addressing
point 2 of `Remaining.lean`), strictly beside words of `M`. -/
theorem conservedOnM_of_breaking_subseq
    (o : Ops V) (o' : Ops (Field → ℂ)) (j : (Field → ℂ) →ₗ[ℂ] V)
    (p : ℕ → ℝ) (c : SU2 → ℝ) (hc : IsCutoff c) (β : ℕ → ℕ → ℝ) (N : ℕ → ℕ → ℕ+)
    (F : ∀ m n, SiteFields o (N m n)) (S : ℕ → Word V → ℂ) (W : Word V → ℂ)
    (M : Submodule ℂ V) (D : Fin 4 → V →ₗ[ℂ] V) (z y : ℂ)
    (t : ℕ → ℕ) (ht : StrictMono t)
    (a b zz yy : ℕ → ℕ → Fin 4 → ℂ)
    (hp : PeriodicLaws o p S) (hw : WordLaws W S) (hl : TargetLabels o o' j)
    (hMpar : ∀ v ∈ M, o.par v ∈ M)
    (hd : ∀ μ v k (i : Fin k) (u : Fin k → V) x, Function.Injective x →
      HasDerivAt (fun s : ℝ => pointsOf W k
        (Function.update x i (x i + s • EuclideanSpace.single μ 1))
        (Function.update u i v)) (pointsOf W k x (Function.update u i (D μ v))) 0)
    (hpos : ∀ᶠ i in atTop, 0 < p (t i))
    (hN : ∀ᶠ i in atTop, Tendsto (fun n => (N (t i) n : ℝ)) atTop atTop)
    (hS : ∀ᶠ i in atTop, ∀ α μ w u, LabelsIn M w →
      Separate (p (t i)) (w ++ [(flow j z y α μ, u)]) → Central (p (t i)) u →
      Tendsto (fun n => (F (t i) n).value (p (t i)) (β (t i) n) c (w ++ [(flow j z y α μ, u)]))
        atTop (𝓝 (S (t i) (w ++ [(flow j z y α μ, u)]))))
    (hs : ∀ᶠ i in atTop, SmoothFieldsOnM (F (t i)) M)
    (hn : ∀ᶠ i in atTop, NearFieldsOnM (F (t i)) M (p (t i)))
    (hr : ∀ᶠ i in atTop, CurrentReadOnM o (p (t i)) c (β (t i)) (N (t i)) (F (t i)) M j z y (zz i) (yy i))
    (hb : ∀ᶠ i in atTop, BreakingVanishesOnM o (p (t i)) hc (β (t i)) (N (t i)) (F (t i)) M (a i) (b i) (zz i) (yy i)) :
    ∀ α, NullOn W M (∑ μ, (if μ = 3 then I else 1 : ℂ) • D μ (j (current z y μ α))) := by
  have hp' : PeriodicLaws o (p ∘ t) (S ∘ t) := periodicLaws_comp_subseq hp ht
  have hw' : WordLaws W (S ∘ t) :=
    ⟨fun w hd' => (hw.limit w hd').comp ht.tendsto_atTop, hw.momentum⟩
  have hcons : ∀ᶠ i in atTop, ∀ α, ConservedAtOnM (p (t i)) M (S (t i)) (flow j z y α) := by
    filter_upwards [hpos, hN, hS, hs, hn, hr, hb] with i hpi hNi hSi hsi hni hri hbi
    exact conservedFromBreakingOnM o j (p (t i)) c hc (β (t i)) (N (t i)) (F (t i)) M hMpar
      (S (t i)) z y (a i) (b i) (zz i) (yy i) hpi hNi hSi hsi hni hri hbi
  refine conservedFromPeriodsOnM o o' j (p ∘ t) (S ∘ t) W M D z y hp' hw' hl hMpar hd ?_
  intro α
  exact ConservedDefectVanishesOnM.of_eventually (hcons.mono fun _ hi => hi α)

end
end TargetWardSubspace
