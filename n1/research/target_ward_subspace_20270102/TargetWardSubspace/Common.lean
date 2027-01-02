import TargetReconstruction.ConservedFromBreaking
import TargetReconstruction.Statements.OpenInputs
import TargetReconstruction.Statements.BareLabels
import TargetReconstruction.Statements.AverageInputs

/-!
# Shared helpers for finite-cutoff-to-continuum Ward reductions on `M`

Closed, non-circular analytic and combinatorial helpers shared by the six Ward-row
reduction modules (`ConservedOnM`, `MomentumFromFinite`, `AlgebraFromFinite`,
`UpperLowerFromFinite`, `AntisymmetricFromFinite`, `FluxSpinFromFinite`):

* Reusable lattice insertion CLM and forward difference-quotient test function.
* Compact-support separation as the torus period tends to infinity.
* Double-limit vanishing (`n → ∞` at fixed period `m`, then `m → ∞`).
* Subsequence extraction from a uniform complex annulus (`0 < c₀ ≤ ‖w m‖ ≤ C₁`).
* Uniform small-box double-limit lemma for `boxFlux` / `fluxOut`.
* Exact 4D discrete Gauss telescoping theorem on `Lattice N` combined with
  `Paper.SmearedWard.localWard`.
-/

namespace TargetWardSubspace
open Matrix Complex MeasureTheory Filter Paper TargetReconstruction
open scoped Topology SchwartzMap LineDeriv
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-! ## Lattice insertion and forward difference quotients -/

/-- The continuous linear functional given by inserting a lattice field `X`
weighted by `a^4` beside a fixed word `w` on the lattice of spacing `a = d / N`. -/
def insertion {o : Ops V} {N : ℕ+} (F : SiteFields o N) (d β : ℝ) (c : SU2 → ℝ)
    (w : Word V) (X : Lattice N → GaugeField (N*2) → Grassmann N) : Test →L[ℂ] ℂ :=
  ∑ x, (((d / N : ℝ) : ℂ)^4 * expectation β c (fun U =>
      (w.map fun e => F.smeared d e.1 e.2 U).prod * X x U)) •
    (BoundedContinuousFunction.evalCLM ℂ (position (d / N) x)).comp
      (SchwartzMap.toBoundedContinuousFunctionCLM ℂ Space ℂ)

theorem insertion_apply {o : Ops V} {N : ℕ+} (F : SiteFields o N) (d β : ℝ) (c : SU2 → ℝ)
    (w : Word V) (X : Lattice N → GaugeField (N*2) → Grassmann N) (f : Test) :
    insertion F d β c w X f = F.beside d β c 4 w f X := by
  rw [insertion, _root_.sum_apply, SiteFields.beside]
  refine Finset.sum_congr rfl fun x _ => ?_
  change (((d / N : ℝ) : ℂ)^4 * expectation β c _) * f (position (d / N) x) =
    ((d / N : ℝ) : ℂ)^4 * f (position (d / N) x) * expectation β c _
  ring

/-- The forward difference quotient of a Schwartz test function in direction `μ` with step `a`. -/
def quotientTest (f : Test) (a : ℝ) (μ : Fin 4) : Test :=
  (a : ℂ)⁻¹ • (Ward.forward f a μ - f)

theorem quotientTest_spec (f : Test) (a : ℝ) (μ : Fin 4) :
    IsQuotient a μ f (quotientTest f a μ) := by
  intro x
  change (a : ℂ)⁻¹ * (Ward.forward f a μ x - f x) = _
  rw [Ward.forward_apply]

/-- A finite-cutoff sequence of continuous linear functionals converges along
forward difference quotients whenever it converges on all test functions supported in `K`. -/
theorem quotient_limit (L : ℕ → Test →L[ℂ] ℂ) (S : Test → ℂ) (K : Set Space)
    (f : Test) (μ : Fin 4) (a : ℕ → ℝ)
    (hK : IsCompact K) (hf : tsupport f ⊆ interior K)
    (hL : ∀ g : Test, tsupport g ⊆ K → Tendsto (fun n => L n g) atTop (𝓝 (S g)))
    (ha_pos : ∀ n, 0 < a n) (ha_zero : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun n => L n (quotientTest f (a n) μ)) atTop
      (𝓝 (S (∂_{(EuclideanSpace.single μ 1 : Space)} f))) :=
  differenceLimit L S K f μ a (fun n => quotientTest f (a n) μ)
    hK hf hL ha_pos ha_zero (fun n => quotientTest_spec f (a n) μ)

/-! ## Subspace membership helpers -/

theorem labelsIn_append_iff (M : Submodule ℂ V) (u u' : Word V) :
    LabelsIn M (u ++ u') ↔ LabelsIn M u ∧ LabelsIn M u' := by
  simp [LabelsIn, List.mem_append, or_imp, forall_and]

theorem labelsIn_cons (M : Submodule ℂ V) (e : V × Test) (w : Word V) :
    LabelsIn M (e :: w) ↔ e.1 ∈ M ∧ LabelsIn M w := by
  simp [LabelsIn]

theorem labelsIn_singleton_add {M : Submodule ℂ V} {u u' : Word V} {v : V} {f : Test}
    (hu : LabelsIn M (u ++ u')) (hv : v ∈ M) :
    LabelsIn M (u ++ (v, f) :: u') := by
  intro e he
  rcases List.mem_append.mp he with h | h
  · exact hu e (List.mem_append_left _ h)
  · rcases List.mem_cons.mp h with rfl | h'
    · exact hv
    · exact hu e (List.mem_append_right _ h')

theorem labelsIn_of_middle {M : Submodule ℂ V} {u u' : Word V} {v : V} {f : Test}
    (h : LabelsIn M (u ++ (v, f) :: u')) : LabelsIn M (u ++ u') ∧ v ∈ M := by
  refine ⟨fun e he => ?_, h (v, f) (by simp)⟩
  rcases List.mem_append.mp he with h1 | h2
  · exact h e (List.mem_append_left _ h1)
  · exact h e (List.mem_append_right _ (List.mem_cons_of_mem _ h2))

/-! ## Compact supports and torus separation -/

omit [AddCommGroup V] [Module ℂ V] in
theorem disjoined_of_subset {w w' : Word V}
    (h : Disjoined w)
    (hrel : List.Forall₂ (fun e e' => tsupport e'.2 ⊆ tsupport e.2) w w') :
    Disjoined w' := by
  induction hrel with
  | nil => exact ⟨by simp, List.Pairwise.nil⟩
  | @cons a b l l' hab hll ih =>
    have ha_c : IsCompact (tsupport a.2) := h.1 a (by simp)
    have hrest : Disjoined l := ⟨fun e he => h.1 e (by simp [he]), h.2.tail⟩
    have ih' := ih hrest
    have hb_c : IsCompact (tsupport b.2) := ha_c.of_isClosed_subset (isClosed_tsupport _) hab
    refine ⟨fun e he => ?_, List.pairwise_cons.mpr ⟨?_, ih'.2⟩⟩
    · rcases List.mem_cons.mp he with rfl | he'
      · exact hb_c
      · exact ih'.1 e he'
    · intro e' he'
      have hmem_ex : ∀ {p q : Word V}, List.Forall₂ (fun x y => tsupport y.2 ⊆ tsupport x.2) p q →
          ∀ y ∈ q, ∃ x ∈ p, tsupport y.2 ⊆ tsupport x.2 := by
        intro p q hr
        induction hr with
        | nil => intro _ h; simp at h
        | cons hxy _ ihq =>
          intro y hy
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact ⟨_, List.mem_cons_self, hxy⟩
          · obtain ⟨x, hx, hsub⟩ := ihq y hy'
            exact ⟨x, List.mem_cons_of_mem _ hx, hsub⟩
      obtain ⟨e, he, hsub⟩ := hmem_ex hll e' he'
      have hd : Disjoint (tsupport a.2) (tsupport e.2) :=
        (List.pairwise_cons.mp h.2).1 e he
      exact hd.mono hab hsub

private theorem forall2_append {α β : Type*} {R : α → β → Prop} {l₁ l₂ : List α} {r₁ r₂ : List β}
    (h₁ : List.Forall₂ R l₁ r₁) (h₂ : List.Forall₂ R l₂ r₂) :
    List.Forall₂ R (l₁ ++ l₂) (r₁ ++ r₂) := by
  induction h₁ with
  | nil => simpa using h₂
  | cons ha _ ih => exact List.Forall₂.cons ha ih

omit [AddCommGroup V] [Module ℂ V] in
theorem disjoined_update_label {u u' : Word V} {v v' : V} {f : Test}
    (h : Disjoined (u ++ (v, f) :: u')) :
    Disjoined (u ++ (v', f) :: u') := by
  refine disjoined_of_subset h (forall2_append ?_ (List.Forall₂.cons Set.Subset.rfl ?_))
  · exact List.forall₂_same.mpr fun _ _ => Set.Subset.rfl
  · exact List.forall₂_same.mpr fun _ _ => Set.Subset.rfl

omit [AddCommGroup V] [Module ℂ V] in
theorem disjoined_update_test {u u' : Word V} {v v' : V} {f g : Test}
    (h : Disjoined (u ++ (v, f) :: u')) (hsub : tsupport g ⊆ tsupport f) :
    Disjoined (u ++ (v', g) :: u') := by
  refine disjoined_of_subset h (forall2_append ?_ (List.Forall₂.cons hsub ?_))
  · exact List.forall₂_same.mpr fun _ _ => Set.Subset.rfl
  · exact List.forall₂_same.mpr fun _ _ => Set.Subset.rfl

omit [AddCommGroup V] [Module ℂ V] in
theorem disjoined_cons_front {w : Word V} {v : V} {g : Test}
    (hw : Disjoined w) (hg : HasCompactSupport g)
    (hd : ∀ e ∈ w, Disjoint (tsupport g) (tsupport e.2)) :
    Disjoined ((v, g) :: w) :=
  ⟨fun e he => by
    rcases List.mem_cons.mp he with rfl | he'
    · exact hg
    · exact hw.1 e he',
   List.pairwise_cons.mpr ⟨hd, hw.2⟩⟩

omit [AddCommGroup V] [Module ℂ V] in
private theorem compact_disjoint_pos_sep {A B : Set Space}
    (hA : IsCompact A) (hB : IsCompact B) (hdisj : Disjoint A B) :
    ∃ ε > 0, ∀ x ∈ A, ∀ y ∈ B, ε ≤ ‖x - y‖ := by
  by_cases hne : A.Nonempty ∧ B.Nonempty
  · obtain ⟨x, hx, hmin⟩ := hA.exists_isMinOn hne.1 (Metric.continuous_infDist_pt B).continuousOn
    have hpos : 0 < Metric.infDist x B :=
      (hB.isClosed.notMem_iff_infDist_pos hne.2).mp (Set.disjoint_left.mp hdisj hx)
    refine ⟨Metric.infDist x B, hpos, fun a ha b hb => ?_⟩
    calc Metric.infDist x B ≤ Metric.infDist a B := hmin ha
      _ ≤ dist a b := Metric.infDist_le_dist_of_mem hb
      _ = ‖a - b‖ := dist_eq_norm a b
  · refine ⟨1, one_pos, fun x hx y hy => ?_⟩
    exact absurd ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ hne

omit [AddCommGroup V] [Module ℂ V] in
private theorem head_pair_sep {A : Set Space} (hA : IsCompact A)
    {w : Word V} (hcomp : ∀ e ∈ w, HasCompactSupport e.2)
    (hdisj : ∀ e ∈ w, Disjoint A (tsupport e.2)) :
    ∃ ε > 0, ∀ e ∈ w, ∀ x ∈ A, ∀ y ∈ tsupport e.2, ε ≤ ‖x - y‖ := by
  induction w with
  | nil => exact ⟨1, one_pos, fun _ h => by simp at h⟩
  | cons e w ih =>
    obtain ⟨ε1, hε1, h1⟩ := ih (fun a ha => hcomp a (by simp [ha])) (fun a ha => hdisj a (by simp [ha]))
    obtain ⟨ε2, hε2, h2⟩ := compact_disjoint_pos_sep hA (hcomp e (by simp)) (hdisj e (by simp))
    refine ⟨min ε1 ε2, lt_min hε1 hε2, fun a ha x hx y hy => ?_⟩
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact (min_le_right ε1 ε2).trans (h2 x hx y hy)
    · exact (min_le_left ε1 ε2).trans (h1 a ha' x hx y hy)

omit [AddCommGroup V] [Module ℂ V] in
private theorem disjoined_norm_bound {w : Word V} (hw : Disjoined w) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ e ∈ w, ∀ x ∈ tsupport e.2, ‖x‖ ≤ C := by
  induction w with
  | nil => exact ⟨0, le_rfl, fun _ h => by simp at h⟩
  | cons e w ih =>
    have hw' : Disjoined w := ⟨fun a ha => hw.1 a (by simp [ha]), hw.2.tail⟩
    obtain ⟨C1, hC1, hb1⟩ := ih hw'
    obtain ⟨C2, hb2⟩ := (hw.1 e (by simp)).isBounded.exists_norm_le
    refine ⟨max C1 (max C2 0), le_trans hC1 (le_max_left _ _), fun a ha x hx => ?_⟩
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact (hb2 x hx).trans ((le_max_left C2 0).trans (le_max_right _ _))
    · exact (hb1 a ha' x hx).trans (le_max_left _ _)

omit [AddCommGroup V] [Module ℂ V] in
private theorem disjoined_pair_sep {w : Word V} (hw : Disjoined w) :
    ∃ ε : ℝ, 0 < ε ∧
      w.Pairwise fun e e' => ∀ x ∈ tsupport e.2, ∀ y ∈ tsupport e'.2, ε ≤ ‖x - y‖ := by
  induction w with
  | nil => exact ⟨1, one_pos, List.Pairwise.nil⟩
  | cons e w ih =>
    have hw' : Disjoined w := ⟨fun a ha => hw.1 a (by simp [ha]), hw.2.tail⟩
    obtain ⟨ε1, hε1, hp1⟩ := ih hw'
    obtain ⟨ε2, hε2, hp2⟩ := head_pair_sep (hw.1 e (by simp)) hw'.1 (List.pairwise_cons.mp hw.2).1
    refine ⟨min ε1 ε2, lt_min hε1 hε2, List.pairwise_cons.mpr ⟨?_, ?_⟩⟩
    · intro a ha x hx y hy
      exact (min_le_right ε1 ε2).trans (hp2 a ha x hx y hy)
    · exact hp1.imp fun h x hx y hy => (min_le_left ε1 ε2).trans (h x hx y hy)

omit [AddCommGroup V] [Module ℂ V] in
/-- For any word with compact pairwise-disjoint supports, once the period `p m` is
large enough the word is `Separate (p m)` and every test function is `Central (p m)`. -/
theorem disjoined_eventually_separate {p : ℕ → ℝ} (hp : Tendsto p atTop atTop)
    {w : Word V} (hw : Disjoined w) :
    ∀ᶠ m in atTop, Separate (p m) w ∧ ∀ e ∈ w, Central (p m) e.2 := by
  obtain ⟨C, hC0, hC⟩ := disjoined_norm_bound hw
  obtain ⟨ε0, hε0, hpair⟩ := disjoined_pair_sep hw
  let ε := min ε0 1
  have hε : 0 < ε := lt_min hε0 one_pos
  filter_upwards [hp.eventually_ge_atTop (4 * C + 2)] with m hm
  have hm_pos : 0 < p m := by linarith
  refine ⟨⟨ε, hε, hw.1, ?_⟩, ?_⟩
  · refine List.Pairwise.imp_of_mem (fun {a b} ha hb hab x hx y hy n => ?_) hpair
    by_cases hn : n = 0
    · subst hn
      have hz : (WithLp.toLp 2 fun _ : Fin 4 => (0 : ℝ) : Space) = 0 := rfl
      simp only [Pi.zero_apply, Int.cast_zero, hz, smul_zero, sub_zero]
      exact (min_le_left ε0 1).trans (hab x hx y hy)
    · have hex : ∃ μ : Fin 4, n μ ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hn (funext hall)
      obtain ⟨μ, hμ⟩ := hex
      have h1 : (1 : ℝ) ≤ |(n μ : ℝ)| := by
        have : (1 : ℤ) ≤ |n μ| := Int.one_le_abs hμ
        exact_mod_cast this
      have hxμ : |x μ| ≤ C := by
        rw [← Real.norm_eq_abs]
        exact (PiLp.norm_apply_le x μ).trans (hC a ha x hx)
      have hyμ : |y μ| ≤ C := by
        rw [← Real.norm_eq_abs]
        exact (PiLp.norm_apply_le y μ).trans (hC b hb y hy)
      have hcoord : p m - 2 * C ≤ |(x - y - p m • (WithLp.toLp 2 fun μ => (n μ : ℝ) : Space)) μ| := by
        have hpmn : p m ≤ |p m * (n μ : ℝ)| := by
          rw [abs_mul, abs_of_pos hm_pos]
          nlinarith
        have hxy : |x μ - y μ| ≤ 2 * C := by
          calc |x μ - y μ| ≤ |x μ| + |y μ| := abs_sub _ _
            _ ≤ C + C := add_le_add hxμ hyμ
            _ = 2 * C := by ring
        have htri : |p m * (n μ : ℝ)| - |x μ - y μ| ≤ |(x μ - y μ) - p m * (n μ : ℝ)| := by
          have := abs_sub_abs_le_abs_sub (p m * (n μ : ℝ)) (x μ - y μ)
          rw [abs_sub_comm (p m * (n μ : ℝ)) (x μ - y μ)] at this
          linarith
        have heval : (x - y - p m • (WithLp.toLp 2 fun ν => (n ν : ℝ) : Space)) μ =
            (x μ - y μ) - p m * (n μ : ℝ) := by simp
        rw [heval]
        linarith
      have hnorm : |(x - y - p m • (WithLp.toLp 2 fun ν => (n ν : ℝ) : Space)) μ| ≤
          ‖x - y - p m • (WithLp.toLp 2 fun ν => (n ν : ℝ) : Space)‖ := by
        rw [← Real.norm_eq_abs]
        exact PiLp.norm_apply_le _ μ
      have hε1 : ε ≤ 1 := min_le_right ε0 1
      linarith
  · intro e he x hx μ
    have hxμ : |x μ| ≤ C := by
      rw [← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le x μ).trans (hC e he x hx)
    linarith

/-! ## Double limits and annulus subsequences -/

/-- If `f m n → g m` as `n → ∞`, `g m → L` as `m → ∞`, and `‖f m n‖ ≤ δ m` eventually
with `δ m → 0`, then `L = 0`. -/
theorem double_limit_zero {f : ℕ → ℕ → ℂ} {g : ℕ → ℂ} {L : ℂ} {δ : ℕ → ℝ}
    (hf : ∀ᶠ m in atTop, Tendsto (fun n => f m n) atTop (𝓝 (g m)))
    (hg : Tendsto g atTop (𝓝 L))
    (hδ : Tendsto δ atTop (𝓝 0))
    (hbound : ∀ᶠ m in atTop, ∀ᶠ n in atTop, ‖f m n‖ ≤ δ m) :
    L = 0 := by
  have hg_le : ∀ᶠ m in atTop, ‖g m‖ ≤ δ m := by
    filter_upwards [hf, hbound] with m hfm hbm
    exact le_of_tendsto hfm.norm hbm
  have hnorm_zero : ‖L‖ ≤ 0 :=
    le_of_tendsto_of_tendsto hg.norm hδ hg_le
  exact norm_le_zero_iff.mp hnorm_zero

/-- From `a m n → a m → a` and `a m n - b m n → 0` (via `δ m → 0`), we get `a = b`. -/
theorem double_limit_eq {a b : ℕ → ℕ → ℂ} {am bm : ℕ → ℂ} {a₀ b₀ : ℂ} {δ : ℕ → ℝ}
    (ha : ∀ᶠ m in atTop, Tendsto (fun n => a m n) atTop (𝓝 (am m)))
    (hb : ∀ᶠ m in atTop, Tendsto (fun n => b m n) atTop (𝓝 (bm m)))
    (ham : Tendsto am atTop (𝓝 a₀))
    (hbm : Tendsto bm atTop (𝓝 b₀))
    (hδ : Tendsto δ atTop (𝓝 0))
    (hbound : ∀ᶠ m in atTop, ∀ᶠ n in atTop, ‖a m n - b m n‖ ≤ δ m) :
    a₀ = b₀ :=
  sub_eq_zero.mp (double_limit_zero
    (by filter_upwards [ha, hb] with m h1 h2; exact h1.sub h2)
    (ham.sub hbm) hδ hbound)

/-- A sequence of complex numbers eventually lying in an annulus `0 < c₀ ≤ ‖w m‖ ≤ C₁`
admits a strictly monotone subsequence converging to a nonzero limit. -/
theorem annulus_subseq {w : ℕ → ℂ} {c₀ C₁ : ℝ} (hc₀ : 0 < c₀)
    (hb : ∀ᶠ m in atTop, c₀ ≤ ‖w m‖ ∧ ‖w m‖ ≤ C₁) :
    ∃ (t : ℕ → ℕ) (w₀ : ℂ), StrictMono t ∧ Tendsto (fun i => w (t i)) atTop (𝓝 w₀) ∧ w₀ ≠ 0 := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp hb
  have hmem : ∀ k : ℕ, w (k + M) ∈ Metric.closedBall (0 : ℂ) C₁ := fun k => by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hM (k + M) (Nat.le_add_left M k)).2
  obtain ⟨w₀, _, s, hs, hlim⟩ := (isCompact_closedBall (0 : ℂ) C₁).tendsto_subseq hmem
  let t : ℕ → ℕ := fun i => s i + M
  have ht : StrictMono t := fun i j hij => Nat.add_lt_add_right (hs hij) M
  have hlo : c₀ ≤ ‖w₀‖ :=
    ge_of_tendsto hlim.norm (Eventually.of_forall fun i => (hM (t i) (Nat.le_add_left M _)).1)
  have hne : w₀ ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hlo
    linarith
  exact ⟨t, w₀, ht, hlim, hne⟩

/-- Uniform small-box double-limit transfer into `Tendsto F (𝓝[>] 0) (𝓝 target)`. -/
theorem flux_double_limit_zero {F : ℝ → ℂ} {target : ℂ} {r₀ : ℝ}
    {Fmn : ℕ → ℕ → ℝ → ℂ} {tmn : ℕ → ℕ → ℂ}
    (hF : ∀ r ∈ Set.Ioo 0 r₀, ∃ Fm : ℕ → ℂ,
      (∀ᶠ m in atTop, Tendsto (fun n => Fmn m n r) atTop (𝓝 (Fm m))) ∧
      Tendsto Fm atTop (𝓝 (F r)))
    (ht : ∃ tm : ℕ → ℂ,
      (∀ᶠ m in atTop, Tendsto (fun n => tmn m n) atTop (𝓝 (tm m))) ∧
      Tendsto tm atTop (𝓝 target))
    (hdef : ∀ η > 0, ∃ r₁ ∈ Set.Ioo 0 r₀, ∀ r ∈ Set.Ioo 0 r₁,
      ∀ᶠ m in atTop, ∀ᶠ n in atTop, ‖Fmn m n r - tmn m n‖ ≤ η) :
    Tendsto F (𝓝[>] 0) (𝓝 target) := by
  obtain ⟨tm, htm_n, htm⟩ := ht
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨r₁, hr₁, hbound⟩ := hdef (ε / 2) (half_pos hε)
  refine ⟨r₁, hr₁.1, fun r hr_pos hr_dist => ?_⟩
  have hr_lt : r < r₁ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos] at hr_dist
    exact hr_dist
  have hr_in : r ∈ Set.Ioo 0 r₁ := ⟨hr_pos, hr_lt⟩
  have hr_in0 : r ∈ Set.Ioo 0 r₀ := ⟨hr_pos, hr_lt.trans hr₁.2⟩
  obtain ⟨Fm, hFm_n, hFm⟩ := hF r hr_in0
  have hm_le : ∀ᶠ m in atTop, ‖Fm m - tm m‖ ≤ ε / 2 := by
    filter_upwards [hFm_n, htm_n, hbound r hr_in] with m h1 h2 h3
    exact le_of_tendsto (h1.sub h2).norm h3
  have hdist_le : ‖F r - target‖ ≤ ε / 2 :=
    le_of_tendsto (hFm.sub htm).norm hm_le
  rw [dist_eq_norm]
  linarith

/-! ## Exact 4D discrete Gauss telescoping theorem on `Lattice N` -/

/-- The lattice site at offset `s` from the lower corner `x₀`. -/
def boxSite {N : ℕ+} (x₀ : Lattice N) (s : Fin 4 → ℕ) : Lattice N :=
  fun μ => x₀ μ + (s μ : ZMod N)

/-- The finite index set of a 4D discrete box with side lengths `L μ`. -/
def boxIdx (L : Fin 4 → ℕ) : Finset (Fin 4 → ℕ) :=
  Fintype.piFinset fun μ => Finset.range (L μ)

/-- The 3D face index set perpendicular to direction `μ`. -/
def faceIdx (L : Fin 4 → ℕ) (μ : Fin 4) : Finset (Fin 3 → ℕ) :=
  Fintype.piFinset fun j => Finset.range (L (μ.succAbove j))

/-- Site on the upper face perpendicular to `μ`. -/
def faceHi {N : ℕ+} (x₀ : Lattice N) (L : Fin 4 → ℕ) (μ : Fin 4) (p : Fin 3 → ℕ) : Lattice N :=
  boxSite x₀ (μ.insertNth (L μ - 1) p)

/-- Site just outside the lower face perpendicular to `μ`. -/
def faceLo {N : ℕ+} (x₀ : Lattice N) (μ : Fin 4) (p : Fin 3 → ℕ) : Lattice N :=
  boxSite x₀ (μ.insertNth 0 p) - unitStep μ

private theorem telescope_range (g : ℕ → ℂ) (k : ℕ) :
    ∑ i ∈ Finset.range k, (g (i + 1) - g i) = g k - g 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    ring

private theorem boxSite_sub_step {N : ℕ+} (x₀ : Lattice N) (μ : Fin 4)
    (p : Fin 3 → ℕ) (i : ℕ) :
    boxSite x₀ (μ.insertNth (i + 1) p) - unitStep μ = boxSite x₀ (μ.insertNth i p) := by
  funext ν
  by_cases h : ν = μ
  · subst h
    simp only [boxSite, unitStep, Fin.insertNth_apply_same, Pi.sub_apply, Pi.single_eq_same,
      Nat.cast_add, Nat.cast_one]
    ring
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq h
    simp [boxSite, unitStep, Fin.succAbove_ne]

/-- Exact 4D discrete Gauss divergence theorem on any box with positive side lengths `L μ`. -/
theorem discrete_gauss_box {N : ℕ+} (x₀ : Lattice N) (L : Fin 4 → ℕ)
    (hL : ∀ μ, 0 < L μ) (J : Lattice N → Fin 4 → ℂ) :
    ∑ s ∈ boxIdx L, ∑ μ : Fin 4, (J (boxSite x₀ s) μ - J (boxSite x₀ s - unitStep μ) μ) =
    ∑ μ : Fin 4, ∑ p ∈ faceIdx L μ, (J (faceHi x₀ L μ p) μ - J (faceLo x₀ μ p) μ) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ _ => ?_
  let e : (ℕ × (Fin 3 → ℕ)) ≃ (Fin 4 → ℕ) :=
    { toFun := fun q => μ.insertNth q.1 q.2
      invFun := fun s => (s μ, fun j => s (μ.succAbove j))
      left_inv := fun ⟨i, p⟩ => by
        refine Prod.ext (by simp) (funext fun j => by simp)
      right_inv := fun s => by
        funext ν
        by_cases h : ν = μ
        · subst h; simp
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq h
          simp }
  have hmem : ∀ q : ℕ × (Fin 3 → ℕ),
      e q ∈ boxIdx L ↔ q ∈ Finset.range (L μ) ×ˢ faceIdx L μ := by
    intro ⟨i, p⟩
    simp only [e, Equiv.coe_fn_mk, boxIdx, faceIdx, Fintype.mem_piFinset, Finset.mem_product,
      Finset.mem_range]
    constructor
    · intro h
      exact ⟨by simpa using h μ, fun j => by simpa using h (μ.succAbove j)⟩
    · rintro ⟨hi, hp⟩ ν
      by_cases h : ν = μ
      · subst h; simpa using hi
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq h
        simpa using hp j
  have hbij : ∑ s ∈ boxIdx L, (J (boxSite x₀ s) μ - J (boxSite x₀ s - unitStep μ) μ) =
      ∑ p ∈ faceIdx L μ, ∑ i ∈ Finset.range (L μ),
        (J (boxSite x₀ (μ.insertNth i p)) μ - J (boxSite x₀ (μ.insertNth i p) - unitStep μ) μ) := by
    rw [Finset.sum_comm]
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun s _ => e.symm s) ?_ ?_ ?_ ?_
    · intro s hs
      exact (hmem (e.symm s)).mp (by simpa using hs)
    · intro s₁ _ s₂ _ h
      exact e.symm.injective h
    · intro q hq
      exact ⟨e q, (hmem q).mpr hq, by simp⟩
    · intro s _
      change J (boxSite x₀ s) μ - J (boxSite x₀ s - unitStep μ) μ =
        J (boxSite x₀ (e (e.symm s))) μ - J (boxSite x₀ (e (e.symm s)) - unitStep μ) μ
      rw [e.apply_symm_apply]
  rw [hbij]
  refine Finset.sum_congr rfl fun p _ => ?_
  let g : ℕ → ℂ := fun i => J (boxSite x₀ (μ.insertNth i p) - unitStep μ) μ
  have hterm : ∀ i : ℕ,
      J (boxSite x₀ (μ.insertNth i p)) μ - J (boxSite x₀ (μ.insertNth i p) - unitStep μ) μ =
      g (i + 1) - g i := fun i => by
    simp only [g, boxSite_sub_step]
  simp_rw [hterm]
  rw [telescope_range g (L μ)]
  have hhi : g (L μ) = J (faceHi x₀ L μ p) μ := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (hL μ).ne'
    simp only [g, hk, Nat.succ_sub_one, boxSite_sub_step, faceHi]
  rw [hhi]
  rfl

/-- Exact combination of the 4D discrete Gauss theorem with `Paper.SmearedWard.localWard`:
the discrete surface flux of `SmearedWard.mixed` through the 8 faces of any box equals the
sum of `SmearedWard.contact` inside the box minus the sum of `SmearedWard.remainder`. -/
theorem discrete_gauss_localWard {N : ℕ+} (β : ℝ) {c : SU2 → ℝ} (hc : IsCutoff c)
    (a b z y : ℂ) (α : Fin 4) {O : GaugeField (N*2) → Grassmann N} (hO : Smooth O)
    (x₀ : Lattice N) (L : Fin 4 → ℕ) (hL : ∀ μ, 0 < L μ) :
    ∑ μ : Fin 4, ∑ p ∈ faceIdx L μ,
      (expectation β c (fun U => O U * SmearedWard.mixed z y (faceHi x₀ L μ p) μ α U) -
       expectation β c (fun U => O U * SmearedWard.mixed z y (faceLo x₀ μ p) μ α U)) =
    ∑ s ∈ boxIdx L,
      (SmearedWard.contact β c a b (boxSite x₀ s) α O -
       expectation β c (fun U =>
         O U * SmearedWard.remainder β (wilsonFamily N β hc) a b z y (boxSite x₀ s) α U)) := by
  let J : Lattice N → Fin 4 → ℂ :=
    fun x μ => expectation β c fun U => O U * SmearedWard.mixed z y x μ α U
  rw [← discrete_gauss_box x₀ L hL J]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hw := SmearedWard.localWard β hc a b z y (boxSite x₀ s) α hO
  dsimp only [J]
  linear_combination hw

/-! ## Shared `Separate` and slot-indexing helpers -/

omit [AddCommGroup V] [Module ℂ V] in
theorem separate_update_label {d : ℝ} {u u' : Word V} {v v' : V} {f : Test}
    (h : Separate d (u ++ (v, f) :: u')) : Separate d (u ++ (v', f) :: u') := by
  obtain ⟨ε, hε, hc, hp⟩ := h
  refine ⟨ε, hε, fun e he => ?_, ?_⟩
  · rcases List.mem_append.mp he with hu | hrest
    · exact hc e (List.mem_append_left _ hu)
    · rcases List.mem_cons.mp hrest with rfl | hu'
      · exact hc (v, f) (by simp)
      · exact hc e (List.mem_append_right _ (List.mem_cons_of_mem _ hu'))
  · obtain ⟨hpu, hpr, hcross⟩ := List.pairwise_append.mp hp
    obtain ⟨hhead, hpu'⟩ := List.pairwise_cons.mp hpr
    refine List.pairwise_append.mpr ⟨hpu, List.pairwise_cons.mpr ⟨hhead, hpu'⟩, fun a ha b hb => ?_⟩
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact hcross a ha (v, f) (by simp)
    · exact hcross a ha b (List.mem_cons_of_mem _ hb')

omit [AddCommGroup V] [Module ℂ V] in
theorem separate_perm {d : ℝ} {w w' : Word V} (h : Separate d w) (hp : w.Perm w') :
    Separate d w' := by
  obtain ⟨ε, hε, hc, hpair⟩ := h
  refine ⟨ε, hε, fun e he => hc e (hp.mem_iff.mpr he), ?_⟩
  exact (hp.pairwise_iff (fun {a b} hab x hx y hy n => by
    have := hab y hy x hx (-n)
    rw [show x - y - d • (WithLp.toLp 2 fun μ => (n μ : ℝ) : Space) =
        -(y - x - d • (WithLp.toLp 2 fun μ => ((-n) μ : ℝ) : Space)) by
          ext μ; simp; ring, norm_neg]
    exact this)).mp hpair

omit [AddCommGroup V] [Module ℂ V] in
theorem separate_move_middle_end {d : ℝ} {u u' : Word V} {v v' : V} {f : Test}
    (h : Separate d (u ++ (v, f) :: u')) : Separate d ((u ++ u') ++ [(v', f)]) := by
  have h1 : Separate d (u ++ (v', f) :: u') := separate_update_label h
  refine separate_perm h1 ?_
  rw [List.append_assoc]
  exact (List.perm_append_singleton (v', f) u').symm.append_left u

omit [AddCommGroup V] [Module ℂ V] in
theorem separate_move_end_middle {d : ℝ} {u u' : Word V} {v v' : V} {f : Test}
    (h : Separate d ((u ++ u') ++ [(v, f)])) : Separate d (u ++ (v', f) :: u') := by
  have h1 : Separate d (u ++ (v, f) :: u') := by
    refine separate_perm h ?_
    rw [List.append_assoc]
    exact (List.perm_append_singleton (v, f) u').append_left u
  exact separate_update_label h1

omit [AddCommGroup V] [Module ℂ V] in
/-- Represent `u ++ (v, f) :: u'` as `Words.word lbl tst` with slot index `i`. -/
theorem slot_word_repr (u u' : Word V) (v0 : V) (f0 : Test) :
    let w0 : Word V := u ++ (v0, f0) :: u'
    let k := w0.length
    let i : Fin k := ⟨u.length, by dsimp only [k, w0]; rw [List.length_append, List.length_cons]; omega⟩
    let lbl : Fin k → V := fun r => (w0.get r).1
    let tst : Fin k → Test := fun r => (w0.get r).2
    lbl i = v0 ∧ tst i = f0 ∧
    (∀ (a : V) (g : Test),
      Words.word (Function.update lbl i a) (Function.update tst i g) = u ++ (a, g) :: u') := by
  intro w0 k i lbl tst
  have hi_eq : w0.get i = (v0, f0) := by
    change w0[u.length]'(by rw [List.length_append, List.length_cons]; omega) = (v0, f0)
    simp [w0]
  refine ⟨by change (w0.get i).1 = v0; rw [hi_eq], by change (w0.get i).2 = f0; rw [hi_eq], fun a g => ?_⟩
  apply List.ext_getElem
  · simp [Words.word, w0, k]; omega
  · intro r hr1 hr2
    simp only [Words.word, List.getElem_ofFn]
    have hrk : r < k := by simpa [Words.word] using hr1
    by_cases hri : r = u.length
    · subst hri
      have hfin : (⟨u.length, hrk⟩ : Fin k) = i := rfl
      simp [hfin]
    · have hne : (⟨r, hrk⟩ : Fin k) ≠ i := fun he => hri (congrArg Fin.val he)
      rw [Function.update_of_ne hne, Function.update_of_ne hne]
      change w0[r]'hrk = (u ++ (a, g) :: u')[r]'hr2
      by_cases hlt : r < u.length
      · rw [List.getElem_append_left hlt, List.getElem_append_left hlt]
      · have hgt : u.length < r := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm hri)
        have hle : u.length ≤ r := Nat.le_of_lt hgt
        rw [List.getElem_append_right hle, List.getElem_append_right hle]
        have hpos : 0 < r - u.length := Nat.sub_pos_of_lt hgt
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
        simp only [hm, List.getElem_cons_succ]

end
end TargetWardSubspace
