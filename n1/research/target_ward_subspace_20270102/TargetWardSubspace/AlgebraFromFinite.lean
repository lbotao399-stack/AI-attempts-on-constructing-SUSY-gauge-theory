import TargetWardSubspace.Common

/-!
# Row 18 (`algebra`): finite-cutoff-to-period-to-continuum transfer into `AlgebraOn W M`

Reduces `TargetReconstruction.AlgebraOn W M d δ (fun α => o.adjointVariation (δ α))`
(the exact type of `LimitData.algebra`) to finite-cutoff lattice commutator/variation
identities with explicit vanishing breaking/contact defects **strictly beside words of `M`**.

Includes:
1. `algebraOn_of_periods`: period-level vanishing mixed and zero defects beside words of `M`
   → exact `AlgebraOn W M d δ (fun α => o.adjointVariation (δ α))`.
2. `algebraOn_of_finite_direct`: finite-cutoff-to-period-to-continuum reduction (with
   explicit vanishing breaking/contact defects `η m → 0`) → exact
   `AlgebraOn W M d δ (fun α => o.adjointVariation (δ α))`.
3. `algebraOn_of_finite_difference`: genuine lattice forward-difference-quotient version
   replacing `(d μ v, f)` on the finite lattices by `-(v, quotientTest f (p m / N m n) μ)`,
   using `differenceLimit` at each period and `WardPeriods.parts_word` (non-circularly, from
   `PeriodicLaws`, `WordLaws`, and `laws.derivative`) in the continuum limit!

**What remains open:** the finite-cutoff commutator/variation breaking and contact estimates
themselves beside words of `M`.
-/

namespace TargetWardSubspace
open Matrix Complex MeasureTheory Filter Paper TargetReconstruction
open scoped Topology SchwartzMap LineDeriv
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-! ## Statements -/

/-- The mixed anticommutator defect label appearing in `AlgebraOn.mixed`. -/
def algebraMixedLabel (o : Ops V) (d : Fin 4 → V →ₗ[ℂ] V) (δ : Fin 2 → V →ₗ[ℂ] V)
    (α β : Fin 2) (v : V) : V :=
  δ α (o.adjointVariation (δ β) v) + o.adjointVariation (δ β) (δ α v) -
    (2 : ℂ) • ∑ μ, (sigma μ α β * if μ = 3 then 1 else -I) • d μ v

/-- The chiral anticommutator defect label appearing in `AlgebraOn.zero`. -/
def algebraZeroLabel (δ : Fin 2 → V →ₗ[ℂ] V) (α β : Fin 2) (v : V) : V :=
  δ α (δ β v) + δ β (δ α v)

/-- Vanishing period-level defects for `AlgebraOn W M d δ (fun α => o.adjointVariation (δ α))`. -/
def AlgebraPeriodDefectOnM (o : Ops V) (S : ℕ → Word V → ℂ)
    (M : Submodule ℂ V) (d : Fin 4 → V →ₗ[ℂ] V) (δ : Fin 2 → V →ₗ[ℂ] V) : Prop :=
  (∀ α β (u u' : Word V) (v : V) (f : Test),
    LabelsIn M (u ++ (v, f) :: u') → Disjoined (u ++ (v, f) :: u') →
    Tendsto (fun m => S m (u ++ (algebraMixedLabel o d δ α β v, f) :: u')) atTop (𝓝 0)) ∧
  (∀ α β (u u' : Word V) (v : V) (f : Test),
    LabelsIn M (u ++ (v, f) :: u') → Disjoined (u ++ (v, f) :: u') →
    Tendsto (fun m => S m (u ++ (algebraZeroLabel δ α β v, f) :: u')) atTop (𝓝 0))

/-- Finite-cutoff direct commutator/variation defect beside words of `M` (allowing
finite-cutoff breaking/contact error bounded by `η m → 0`). -/
def FiniteAlgebraDefectOnM (o : Ops V) (p : ℕ → ℝ) (c : SU2 → ℝ) (βc : ℕ → ℕ → ℝ)
    (N : ℕ → ℕ → ℕ+) (F : ∀ m n, SiteFields o (N m n)) (M : Submodule ℂ V)
    (d : Fin 4 → V →ₗ[ℂ] V) (δ : Fin 2 → V →ₗ[ℂ] V) : Prop :=
  (∀ α β (u u' : Word V) (v : V) (f : Test),
    LabelsIn M (u ++ (v, f) :: u') → Disjoined (u ++ (v, f) :: u') →
    ∃ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) ∧
      ∀ᶠ m in atTop, ∀ᶠ n in atTop,
        ‖(F m n).value (p m) (βc m n) c
          (u ++ (algebraMixedLabel o d δ α β v, f) :: u')‖ ≤ η m) ∧
  (∀ α β (u u' : Word V) (v : V) (f : Test),
    LabelsIn M (u ++ (v, f) :: u') → Disjoined (u ++ (v, f) :: u') →
    ∃ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) ∧
      ∀ᶠ m in atTop, ∀ᶠ n in atTop,
        ‖(F m n).value (p m) (βc m n) c
          (u ++ (algebraZeroLabel δ α β v, f) :: u')‖ ≤ η m)

/-- Finite-cutoff mixed identity using lattice difference quotients
`-(v, quotientTest f (p m / N m n) μ)` on the RHS, strictly beside words of `M`. -/
def FiniteAlgebraDiffOnM (o : Ops V) (p : ℕ → ℝ) (c : SU2 → ℝ) (βc : ℕ → ℕ → ℝ)
    (N : ℕ → ℕ → ℕ+) (F : ∀ m n, SiteFields o (N m n))
    (M : Submodule ℂ V) (δ : Fin 2 → V →ₗ[ℂ] V) : Prop :=
  (∀ α β (u u' : Word V) (v : V) (f : Test),
    LabelsIn M (u ++ (v, f) :: u') → Disjoined (u ++ (v, f) :: u') →
    ∃ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) ∧
      ∀ᶠ m in atTop, ∀ᶠ n in atTop,
        ‖(F m n).value (p m) (βc m n) c
            (u ++ (δ α (o.adjointVariation (δ β) v) + o.adjointVariation (δ β) (δ α v), f) :: u') +
          (2 : ℂ) * ∑ μ, (sigma μ α β * if μ = 3 then 1 else -I) *
            (F m n).value (p m) (βc m n) c
              (u ++ (v, quotientTest f (p m / N m n) μ) :: u')‖ ≤ η m) ∧
  (∀ α β (u u' : Word V) (v : V) (f : Test),
    LabelsIn M (u ++ (v, f) :: u') → Disjoined (u ++ (v, f) :: u') →
    ∃ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) ∧
      ∀ᶠ m in atTop, ∀ᶠ n in atTop,
        ‖(F m n).value (p m) (βc m n) c
          (u ++ (algebraZeroLabel δ α β v, f) :: u')‖ ≤ η m)

/-! ## Step 1: Period-level vanishing defects to `AlgebraOn W M` -/

/-- **Row 18 (periods → `AlgebraOn W M`):** exact type match with `LimitData.algebra`. -/
theorem algebraOn_of_periods
    (o : Ops V) (S : ℕ → Word V → ℂ) (W : Word V → ℂ)
    (M : Submodule ℂ V) (d : Fin 4 → V →ₗ[ℂ] V) (δ : Fin 2 → V →ₗ[ℂ] V)
    (hlim : ∀ w, Disjoined w → Tendsto (fun m => S m w) atTop (𝓝 (W w)))
    (hdef : AlgebraPeriodDefectOnM o S M d δ) :
    AlgebraOn W M d δ (fun α => o.adjointVariation (δ α)) where
  mixed α β u u' v f hM hdisj :=
    tendsto_nhds_unique
      (hlim _ (disjoined_update_label (v' := algebraMixedLabel o d δ α β v) hdisj))
      (hdef.1 α β u u' v f hM hdisj)
  zero α β u u' v f hM hdisj :=
    tendsto_nhds_unique
      (hlim _ (disjoined_update_label (v' := algebraZeroLabel δ α β v) hdisj))
      (hdef.2 α β u u' v f hM hdisj)

/-! ## Step 2: Finite-cutoff direct identities to `AlgebraOn W M` -/

/-- **Row 18 (finite cutoffs → periods → `AlgebraOn W M`):** allows an optional further
subsequence `t : ℕ → ℕ` of periods and composite-operator proxy vanishing error
(folded directly into `η m → 0`). -/
theorem algebraOn_of_finite_direct
    (o : Ops V) (p : ℕ → ℝ) (c : SU2 → ℝ) (βc : ℕ → ℕ → ℝ) (N : ℕ → ℕ → ℕ+)
    (F : ∀ m n, SiteFields o (N m n)) (S : ℕ → Word V → ℂ) (W : Word V → ℂ)
    (M : Submodule ℂ V) (d : Fin 4 → V →ₗ[ℂ] V) (δ : Fin 2 → V →ₗ[ℂ] V)
    (t : ℕ → ℕ) (ht : StrictMono t) (hp : Tendsto (p ∘ t) atTop atTop)
    (hcut : ∀ m w, Separate (p m) w →
      Tendsto (fun n => (F m n).value (p m) (βc m n) c w) atTop (𝓝 (S m w)))
    (hlim : ∀ w, Disjoined w → Tendsto (fun m => S m w) atTop (𝓝 (W w)))
    (hdef : FiniteAlgebraDefectOnM o (fun i => p (t i)) c (fun i n => βc (t i) n)
      (fun i n => N (t i) n) (fun i n => F (t i) n) M d δ) :
    AlgebraOn W M d δ (fun α => o.adjointVariation (δ α)) where
  mixed α β u u' v f hM hdisj := by
    obtain ⟨η, hη, hb⟩ := hdef.1 α β u u' v f hM hdisj
    let w' := u ++ (algebraMixedLabel o d δ α β v, f) :: u'
    have hdisj' : Disjoined w' := disjoined_update_label hdisj
    have hfn : ∀ᶠ i in atTop,
        Tendsto (fun n => (F (t i) n).value (p (t i)) (βc (t i) n) c w')
          atTop (𝓝 (S (t i) w')) := by
      filter_upwards [disjoined_eventually_separate hp hdisj'] with i ⟨hsep, _⟩
      exact hcut (t i) w' hsep
    exact double_limit_zero hfn ((hlim w' hdisj').comp ht.tendsto_atTop) hη hb
  zero α β u u' v f hM hdisj := by
    obtain ⟨η, hη, hb⟩ := hdef.2 α β u u' v f hM hdisj
    let w' := u ++ (algebraZeroLabel δ α β v, f) :: u'
    have hdisj' : Disjoined w' := disjoined_update_label hdisj
    have hfn : ∀ᶠ i in atTop,
        Tendsto (fun n => (F (t i) n).value (p (t i)) (βc (t i) n) c w')
          atTop (𝓝 (S (t i) w')) := by
      filter_upwards [disjoined_eventually_separate hp hdisj'] with i ⟨hsep, _⟩
      exact hcut (t i) w' hsep
    exact double_limit_zero hfn ((hlim w' hdisj').comp ht.tendsto_atTop) hη hb

/-! ## Step 3: Lattice difference-quotient form -/

/-- **Row 18 (lattice difference quotients → `AlgebraOn W M`):**
uses `differenceLimit` at each period to pass from `quotientTest f (p m / N m n) μ` to
`∂_μ f`, then `WardPeriods.parts_word` (non-circularly, from `PeriodicLaws`, `WordLaws`,
and `laws.derivative`) to rewrite `-W(u ++ (v, ∂_μ f) :: u') = W(u ++ (d μ v, f) :: u')`. -/
theorem algebraOn_of_finite_difference
    (o : Ops V) (p : ℕ → ℝ) (c : SU2 → ℝ) (βc : ℕ → ℕ → ℝ)
    (N : ℕ → ℕ → ℕ+) (F : ∀ m n, SiteFields o (N m n))
    (S : ℕ → Word V → ℂ) (W : Word V → ℂ)
    (M : Submodule ℂ V) (d : Fin 4 → V →ₗ[ℂ] V) (δ : Fin 2 → V →ₗ[ℂ] V)
    (hp : PeriodicLaws o p S) (hw : WordLaws W S)
    (hpos : ∀ m, 0 < p m) (hN : ∀ m, Tendsto (fun n => (N m n : ℝ)) atTop atTop)
    (hcut : ∀ m w, Separate (p m) w →
      Tendsto (fun n => (F m n).value (p m) (βc m n) c w) atTop (𝓝 (S m w)))
    (hd : ∀ μ v k (i : Fin k) (u : Fin k → V) x, Function.Injective x →
      HasDerivAt (fun t : ℝ => pointsOf W k
        (Function.update x i (x i + t • EuclideanSpace.single μ 1))
        (Function.update u i v)) (pointsOf W k x (Function.update u i (d μ v))) 0)
    (hslot : ∀ m u u' v, ∃ L : ℕ → Test →L[ℂ] ℂ,
      ∀ n g, L n g = (F m n).value (p m) (βc m n) c (u ++ (v, g) :: u'))
    (hdiff : FiniteAlgebraDiffOnM o p c βc N F M δ) :
    AlgebraOn W M d δ (fun α => o.adjointVariation (δ α)) where
  mixed α β u u' v f hM hdisj := by
    obtain ⟨hs, hv⟩ := pointsFromWords V o W p S hp hw
    obtain ⟨η, hη, hb⟩ := hdiff.1 α β u u' v f hM hdisj
    let A := δ α (o.adjointVariation (δ β) v) + o.adjointVariation (δ β) (δ α v)
    let coeff : Fin 4 → ℂ := fun μ => sigma μ α β * if μ = 3 then 1 else -I
    have hm_le : ∀ᶠ m in atTop,
        ‖S m (u ++ (A, f) :: u') +
          (2 : ℂ) * ∑ μ, coeff μ *
            S m (u ++ (v, ∂_{(EuclideanSpace.single μ 1 : Space)} f) :: u')‖ ≤ η m := by
      filter_upwards [disjoined_eventually_separate hp.periods hdisj, hb] with m ⟨hsep, hcent⟩ hbm
      have hA_lim := hcut m (u ++ (A, f) :: u') (separate_update_label hsep)
      have hμ_lim (μ : Fin 4) :
          Tendsto (fun n => (F m n).value (p m) (βc m n) c
            (u ++ (v, quotientTest f (p m / N m n) μ) :: u'))
            atTop (𝓝 (S m (u ++ (v, ∂_{(EuclideanSpace.single μ 1 : Space)} f) :: u'))) := by
        obtain ⟨L, hL⟩ := hslot m u u' v
        obtain ⟨δr, _, hK, hint, htest⟩ :=
          Ward.supportRoom (separate_move_middle_end (v' := 0) hsep) (hcent (v, f) (by simp))
        have hLK : ∀ g : Test, tsupport g ⊆ Metric.cthickening δr (tsupport f) →
            Tendsto (fun n => L n g) atTop (𝓝 (S m (u ++ (v, g) :: u'))) := fun g hg => by
          simpa only [hL] using hcut m _ (separate_move_end_middle (v' := v) ((htest g hg).2 v))
        simpa only [hL] using quotient_limit L (fun g => S m (u ++ (v, g) :: u')) _ f μ
          (fun n => p m / N m n) hK hint hLK
          (fun n => div_pos (hpos m) (by exact_mod_cast (N m n).pos))
          ((hN m).const_div_atTop (p m))
      have htot := hA_lim.add ((tendsto_finsetSum Finset.univ fun μ _ =>
        (hμ_lim μ).const_mul (coeff μ)).const_mul (2 : ℂ))
      exact le_of_tendsto htot.norm hbm
    have hW_zero : W (u ++ (A, f) :: u') +
        (2 : ℂ) * ∑ μ, coeff μ *
          W (u ++ (v, ∂_{(EuclideanSpace.single μ 1 : Space)} f) :: u') = 0 := by
      have hWA := hw.limit _ (disjoined_update_label (v' := A) hdisj)
      have hWμ : Tendsto (fun m => ∑ μ, coeff μ *
          S m (u ++ (v, ∂_{(EuclideanSpace.single μ 1 : Space)} f) :: u'))
          atTop (𝓝 (∑ μ, coeff μ *
            W (u ++ (v, ∂_{(EuclideanSpace.single μ 1 : Space)} f) :: u'))) :=
        tendsto_finsetSum Finset.univ fun μ _ =>
          (hw.limit _ (disjoined_update_test (v' := v) hdisj
            (SchwartzMap.tsupport_lineDerivOp_subset _ _))).const_mul (coeff μ)
      exact norm_le_zero_iff.mp (le_of_tendsto_of_tendsto (hWA.add (hWμ.const_mul (2 : ℂ))).norm hη hm_le)
    let w0 : Word V := u ++ (v, f) :: u'
    let k := w0.length
    let i : Fin k := ⟨u.length, by dsimp only [k, w0]; rw [List.length_append, List.length_cons]; omega⟩
    let lbl : Fin k → V := fun r => (w0.get r).1
    let tst : Fin k → Test := fun r => (w0.get r).2
    obtain ⟨hlbl_i, htst_i, hw_eq⟩ := slot_word_repr u u' v f
    change lbl i = v at hlbl_i
    change tst i = f at htst_i
    change ∀ (a : V) (g : Test),
      Words.word (Function.update lbl i a) (Function.update tst i g) = u ++ (a, g) :: u' at hw_eq
    have hdisj_w : Disjoined (Words.word lbl tst) := by
      have : Words.word lbl tst = w0 := by
        have := hw_eq (lbl i) (tst i)
        rw [Function.update_eq_self, Function.update_eq_self] at this
        simpa only [hlbl_i, htst_i] using this
      exact this.symm ▸ hdisj
    have hlin_val (a b : V) (c1 c2 : ℂ) :
        W (u ++ (c1 • a + c2 • b, f) :: u') =
          c1 * W (u ++ (a, f) :: u') + c2 * W (u ++ (b, f) :: u') := by
      have h1 := hw.limit _ (disjoined_update_label (v' := a) hdisj)
      have h2 := hw.limit _ (disjoined_update_label (v' := b) hdisj)
      have h12 := hw.limit _ (disjoined_update_label (v' := c1 • a + c2 • b) hdisj)
      have heq : ∀ᶠ m in atTop,
          S m (u ++ (c1 • a + c2 • b, f) :: u') =
            c1 * S m (u ++ (a, f) :: u') + c2 * S m (u ++ (b, f) :: u') := by
        filter_upwards [disjoined_eventually_separate hp.periods hdisj] with m ⟨hsep0, _⟩
        have sep : ∀ x : V, Separate (p m) (u ++ (x, f) :: u') := fun _ => separate_update_label hsep0
        have ha1 := hp.linear_label m u u' c1 a (c2 • b) f (sep a)
        have ha2 := hp.linear_label m u u' c2 b 0 f (sep b)
        have hz0 : S m (u ++ (0, f) :: u') = 0 := by
          have := hp.linear_label m u u' 1 0 0 f (sep 0)
          rw [one_smul, zero_add, one_mul] at this
          linear_combination -this
        rw [ha1, show c2 • b = c2 • b + 0 by simp, ha2, hz0]; ring
      exact tendsto_nhds_unique (h12.congr' heq) ((h1.const_mul c1).add (h2.const_mul c2))
    have hibp (μ : Fin 4) :
        W (u ++ (d μ v, f) :: u') =
          -W (u ++ (v, ∂_{(EuclideanSpace.single μ 1 : Space)} f) :: u') := by
      have hd1 := disjoined_update_label (v' := d μ v) hdisj
      have hd2 := disjoined_update_test (v' := v)
        (g := ∂_{(EuclideanSpace.single μ 1 : Space)} f) hdisj
        (SchwartzMap.tsupport_lineDerivOp_subset (EuclideanSpace.single μ 1 : Space) f)
      have h1 : W (u ++ (d μ v, f) :: u') =
          value (pointsOf W) (Words.word (Function.update lbl i (d μ v)) tst) := by
        have h := hw_eq (d μ v) (tst i)
        rw [Function.update_eq_self, htst_i] at h
        rw [hv _ hd1, ← h]
      have h2 : W (u ++ (v, ∂_{(EuclideanSpace.single μ 1 : Space)} f) :: u') =
          value (pointsOf W) (Words.word lbl
            (Function.update tst i (∂_{(EuclideanSpace.single μ 1 : Space)} f))) := by
        have h := hw_eq (lbl i) (∂_{(EuclideanSpace.single μ 1 : Space)} f)
        rw [Function.update_eq_self, hlbl_i] at h
        rw [hv _ hd2, ← h]
      rw [h1, h2]
      have hp' := WardPeriods.parts_word hs hdisj_w i
        (EuclideanSpace.single μ 1 : Space) lbl (Function.update lbl i (d μ v))
        (fun x hx => by
          have := hd μ v k i lbl x hx
          have heq_u : Function.update lbl i v = lbl := by rw [← hlbl_i, Function.update_eq_self]
          rwa [heq_u] at this)
      rwa [htst_i] at hp'
    have hsum_val : W (u ++ (∑ μ, coeff μ • d μ v, f) :: u') =
        ∑ μ, coeff μ * W (u ++ (d μ v, f) :: u') := by
      have hds := disjoined_update_label (v' := ∑ μ, coeff μ • d μ v) hdisj
      have hlhs : W (u ++ (∑ μ, coeff μ • d μ v, f) :: u') =
          value (pointsOf W) (Words.word (Function.update lbl i (∑ μ, coeff μ • d μ v)) tst) := by
        have h := hw_eq (∑ μ, coeff μ • d μ v) (tst i)
        rw [Function.update_eq_self, htst_i] at h
        rw [hv _ hds, ← h]
      rw [hlhs, WardPeriods.value_sum hs hdisj_w i (fun μ => coeff μ • d μ v)]
      refine Finset.sum_congr rfl fun μ _ => ?_
      have hdμ := disjoined_update_label (v' := d μ v) hdisj
      have hrhs : W (u ++ (d μ v, f) :: u') =
          value (pointsOf W) (Words.word (Function.update lbl i (d μ v)) tst) := by
        have h := hw_eq (d μ v) (tst i)
        rw [Function.update_eq_self, htst_i] at h
        rw [hv _ hdμ, ← h]
      rw [hrhs]
      simp only [Words.word, Periodic.Point.value_fn, MultilinearMap.map_update_smul, smul_eq_mul]
      rw [← integral_const_mul]; congr 1; funext x; ring
    have heq : algebraMixedLabel o d δ α β v =
        (1 : ℂ) • A + (-2 : ℂ) • ∑ μ, coeff μ • d μ v := by
      unfold algebraMixedLabel
      simp only [A, coeff, one_smul, neg_smul, sub_eq_add_neg]
    change W (u ++ (algebraMixedLabel o d δ α β v, f) :: u') = 0
    rw [heq, hlin_val, hsum_val]
    simp_rw [hibp, mul_neg, Finset.sum_neg_distrib]
    linear_combination hW_zero
  zero α β u u' v f hM hdisj := by
    obtain ⟨η, hη, hb⟩ := hdiff.2 α β u u' v f hM hdisj
    let w' := u ++ (algebraZeroLabel δ α β v, f) :: u'
    have hdisj' : Disjoined w' := disjoined_update_label hdisj
    have hfn : ∀ᶠ m in atTop,
        Tendsto (fun n => (F m n).value (p m) (βc m n) c w') atTop (𝓝 (S m w')) := by
      filter_upwards [disjoined_eventually_separate hp.periods hdisj'] with m ⟨hsep, _⟩
      exact hcut m w' hsep
    exact double_limit_zero hfn (hw.limit w' hdisj') hη hb

end
end TargetWardSubspace
