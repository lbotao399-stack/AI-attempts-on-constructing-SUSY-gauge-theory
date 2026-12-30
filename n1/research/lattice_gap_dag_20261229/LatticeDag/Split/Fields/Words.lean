import LatticeDag.Split.Fields.Refl3
import LatticeDag.SameLimit
import LatticeDag.Parity

/-!
# `PointFunctions` from `SeparatedWords`
-/

noncomputable section
namespace LatticeDag.Split
open Filter Topology Function MeasureTheory Complex GoT LatticeGap LatticeGap.Xi Xi Compact BoundsSplit FieldNodes LatticeDag.Symmetry OneMap
open scoped ContDiff

/-! ## Continuous functions are determined by tests with separated supports -/

theorem dens_int' {k : ℕ} {g : (Fin k → E4) → ℂ} {O : Set (Fin k → E4)} (hg : ContinuousOn g O) {f : Fin k → Test} (hf : Sp f) (hO : box f ⊆ O) :
    Integrable fun x : Fin k → E4 => g x * ∏ j, f j (x j) := by
  refine (integrableOn_iff_integrable_of_support_subset (s := box f) fun x hx => ?_).mp ?_
  · by_contra n
    exact hx (by beta_reduce; rw [prod_out n, mul_zero])
  · exact ContinuousOn.integrableOn_compact (box_compact hf) ((hg.mono hO).mul (prod_smooth f).continuous.continuousOn)

/-- A continuous function near a point `x₀` with different entries is determined at `x₀` by tests with small supports. -/
theorem zero_local {k : ℕ} {g : (Fin k → E4) → ℂ} {x₀ : Fin k → E4} (hx : Injective x₀) {r : ℝ} (hr : 0 < r) (hg : ContinuousOn g (Metric.ball x₀ r))
    (h : ∀ f : Fin k → Test, Sp f → (∀ j, tsupport (f j) ⊆ Metric.ball (x₀ j) r) → ∫ x : Fin k → E4, g x * ∏ j, f j (x j) = 0) : g x₀ = 0 := by
  by_contra ne
  have ca : ContinuousAt g x₀ := hg.continuousAt (Metric.ball_mem_nhds _ hr)
  have oo : ∀ᶠ x in 𝓝 x₀, Injective x := (injective_open k).mem_nhds hx
  have ev : ∀ᶠ x in 𝓝 x₀, Injective x ∧ ‖g x - g x₀‖ < ‖g x₀‖ / 2 :=
    oo.and (((ca.sub continuousAt_const).norm.eventually_lt continuousAt_const (by simpa using ne)))
  obtain ⟨ε₀, hε₀, ball₀⟩ := Metric.eventually_nhds_iff.1 ev
  obtain ⟨ε, hε, hεr, ball⟩ : ∃ ε > 0, ε ≤ r ∧ ∀ ⦃y⦄, dist y x₀ < ε → Injective y ∧ ‖g y - g x₀‖ < ‖g x₀‖ / 2 :=
    ⟨min ε₀ r, lt_min hε₀ hr, min_le_right _ _, fun y hy => ball₀ (hy.trans_le (min_le_left _ _))⟩
  have cl : ∀ x : Fin k → E4, (∀ j, dist (x j) (x₀ j) ≤ ε / 2) → Injective x ∧ ‖g x - g x₀‖ < ‖g x₀‖ / 2 :=
    fun x hx => ball ((dist_pi_le_iff (by positivity)).2 hx |>.trans_lt (by linarith))
  let b (j : Fin k) : ContDiffBump (x₀ j) := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  have cs (j) : HasCompactSupport fun x => ((b j).normed volume x : ℂ) :=
    (b j).hasCompactSupport_normed.comp_left (g := fun t : ℝ => (t : ℂ)) (by simp)
  let f (j : Fin k) : Test := (cs j).toSchwartzMap (Complex.ofRealCLM.contDiff.comp (b j).contDiff_normed)
  have fe (j x) : f j x = ((b j).normed volume x : ℂ) := rfl
  have fs (j) : tsupport (f j) ⊆ Metric.closedBall (x₀ j) (ε / 2) := by
    have : tsupport (f j) ⊆ tsupport ((b j).normed volume) := closure_mono fun x hx => by
      intro q; exact hx (by rw [fe, q, ofReal_zero])
    rwa [(b j).tsupport_normed_eq] at this
  have sf : Sp f := by
    refine ⟨cs, fun i j l => Set.disjoint_left.2 fun y hy hw => l ?_⟩
    refine (cl (update (update x₀ i y) j y) fun a => ?_).1 ?_
    · by_cases q : a = j
      · subst q; rw [update_self]; exact fs a hw
      · rw [update_of_ne q]
        by_cases q' : a = i
        · subst q'; rw [update_self]; exact fs a hy
        · rw [update_of_ne q', dist_self]; positivity
    · rw [update_self, update_of_ne l, update_self]
  have near : ∀ j, tsupport (f j) ⊆ Metric.ball (x₀ j) r := fun j => (fs j).trans (Metric.closedBall_subset_ball (by linarith))
  have bO : box f ⊆ Metric.ball x₀ r := fun x hx => by
    rw [ball_pi _ hr]; exact fun j _ => near j (hx j trivial)
  have z := h f sf near
  let p : (Fin k → E4) → ℝ := fun x => ∏ j, (b j).normed volume (x j)
  have pe (x : Fin k → E4) : ∏ j, f j (x j) = (p x : ℂ) := by simp only [fe, p, ofReal_prod]
  have p0 (x) : 0 ≤ p x := Finset.prod_nonneg fun j _ => (b j).nonneg_normed _
  have p1 : ∫ x, p x = 1 := by
    rw [integral_fintype_prod_eq_prod]
    exact Finset.prod_eq_one fun j _ => (b j).integral_normed
  have pc : Continuous fun x : Fin k → E4 => ∏ j, f j (x j) := (prod_smooth f).continuous
  have pi' : Integrable fun x : Fin k → E4 => ∏ j, f j (x j) :=
    pc.integrable_of_hasCompactSupport (HasCompactSupport.intro (box_compact sf) fun x hx => prod_out hx)
  have ip : Integrable p := by
    have := pi'.re
    refine this.congr (Eventually.of_forall fun x => ?_)
    beta_reduce; rw [pe]; exact ofReal_re _
  have d : g x₀ = -∫ x : Fin k → E4, (g x - g x₀) * ∏ j, f j (x j) := by
    simp only [sub_mul]
    rw [integral_sub (dens_int' hg sf bO) (pi'.const_mul _), z, integral_const_mul]
    have io : ∫ x, (p x : ℂ) = ((∫ x, p x : ℝ) : ℂ) := integral_ofReal
    simp only [pe]
    rw [io, p1]; simp
  have bd : ‖g x₀‖ ≤ ‖g x₀‖ / 2 := by
    conv_lhs => rw [d, norm_neg]
    calc _ ≤ ∫ x, ‖g x₀‖ / 2 * p x := by
          refine norm_integral_le_of_norm_le (ip.const_mul _) (Eventually.of_forall fun x => ?_)
          rw [norm_mul, pe, norm_real, Real.norm_of_nonneg (p0 x)]
          by_cases m : x ∈ box f
          · exact mul_le_mul_of_nonneg_right (cl x fun j => fs j (m j trivial)).2.le (p0 x)
          · have : p x = 0 := by have := pe x; rw [prod_out m] at this; exact_mod_cast this.symm
            rw [this]; simp
      _ = _ := by rw [integral_const_mul, p1, mul_one]
  have : 0 < ‖g x₀‖ := norm_pos_iff.2 ne
  linarith


theorem zero_of_sep {k : ℕ} {g : (Fin k → E4) → ℂ} (hg : ContinuousOn g {x | Injective x})
    (h : ∀ f : Fin k → Test, Sp f → ∫ x : Fin k → E4, g x * ∏ j, f j (x j) = 0) {x₀ : Fin k → E4}
    (hx : Injective x₀) : g x₀ = 0 := by
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 (injective_open k) x₀ hx
  exact zero_local hx hr (hg.mono hb) fun f hf _ => h f hf

/-! ## Exchange of neighbours on the lattice -/

theorem split_pair {α : Type*} {k : ℕ} (w : Fin k → α) {i j : Fin k} (ij : i.val + 1 = j.val) : ∃ l₁ l₂ : List α,
    List.ofFn w = l₁ ++ w i :: w j :: l₂ ∧ List.ofFn (w ∘ Equiv.swap i j) = l₁ ++ w j :: w i :: l₂ := by
  have hj := j.2
  have key : ∀ (u : Fin k → α), (∀ a, a ≠ i → a ≠ j → u a = w a) →
      List.ofFn u = (List.ofFn w).take i ++ u i :: u j :: (List.ofFn w).drop (i + 2) := by
    intro u hu
    refine List.ext_getElem (by simp; omega) fun n h1 h2 => ?_
    have hn : n < k := by simpa using h1
    have hl : ((List.ofFn w).take i).length = i := by simp
    rw [List.getElem_ofFn]
    rcases lt_trichotomy n i with l | l | l
    · rw [List.getElem_append_left (by omega), List.getElem_take, List.getElem_ofFn]
      exact hu _ (fun e => by simp [← e] at l) fun e => by have := congrArg Fin.val e; simp at this; omega
    · subst l
      rw [List.getElem_append_right (by omega)]; simp [hl]
    · rw [List.getElem_append_right (by omega)]
      obtain ⟨m, rfl⟩ : ∃ m, n = i + 1 + m := ⟨n - (i + 1), by omega⟩
      have e : i + 1 + m - ((List.ofFn w).take i).length = m + 1 := by omega
      simp only [e, List.getElem_cons_succ]
      cases m with
      | zero => simp only [List.getElem_cons_zero]; congr 1; exact Fin.ext (by simpa using ij)
      | succ m =>
        simp only [List.getElem_cons_succ, List.getElem_drop, List.getElem_ofFn]
        rw [hu _ (fun e => by have := congrArg Fin.val e; simp at this; omega) fun e => by have := congrArg Fin.val e; simp at this; omega]
        congr 1; exact Fin.ext (by simp; omega)
  refine ⟨_, _, key w fun _ _ _ => rfl, ?_⟩
  have := key (w ∘ Equiv.swap i j) fun a h1 h2 => by simp [Equiv.swap_apply_of_ne_of_ne h1 h2]
  simpa using this

section lattice
variable {tr : Trajectory} {R : Renormalization tr}

theorem corr_exchange (i N : ℕ) {k : ℕ} {a b : Fin k} (ab : a.val + 1 = b.val) (V : Fin k → Label) (f : Fin k → Test) {s : ℂ}
    (h : ∀ U, R.field i N (V b) (f b) U * R.field i N (V a) (f a) U - s • (R.field i N (V a) (f a) U * R.field i N (V b) (f b) U) ∈ Exchange.null _) :
    R.corr i N (V ∘ Equiv.swap a b) (f ∘ Equiv.swap a b) = s * R.corr i N V f := by
  obtain ⟨l₁, l₂, e1, e2⟩ := split_pair (fun j => (V j, f j)) ab
  have e2' : (List.ofFn fun j => ((V ∘ Equiv.swap a b) j, (f ∘ Equiv.swap a b) j)) = l₁ ++ (V b, f b) :: (V a, f a) :: l₂ := e2
  rw [← corrA_ofFn, ← corrA_ofFn, e1, e2']
  refine Exchange.expect_of_null fun U => ?_
  have := Exchange.null_mul_right (Exchange.null_mul_left (h U) (l₁.map fun p => R.field i N p.1 p.2 U).prod) (l₂.map fun p => R.field i N p.1 p.2 U).prod
  convert this using 1
  simp [mul_assoc, mul_sub, sub_mul]

theorem field_par (cov : Covariant R) (i N : ℕ) {V : Label} (f : Test) (U : XuGap.ActualFiniteSU2OverlapU01.Config (tr.size i N)) :
    (lpar V = V → R.field i N V f U ∈ Exchange.Par (tr.size i N) 0) ∧ (lpar V = -V → R.field i N V f U ∈ Exchange.Par (tr.size i N) 1) := by
  constructor <;> intro e
  · exact sub_mem (Exchange.smear_par R i N (fun γ => ren_par cov 0 (by simpa using e) i N γ) f U) (Exchange.Par.scalar _)
  · have p := Exchange.smear_par R i N (fun γ => ren_par cov 1 (by simpa [ZMod.val_one] using e) i N γ) f
    have q : R.field i N V f U = R.smear i N V f U - algebraMap ℂ _ (expect (tr.β i N) (tr.m i N) (R.smear i N V f)) := rfl
    rw [q, Exchange.expect_odd _ _ p, map_zero, sub_zero]; exact p U

end lattice

/-! ## `PointFunctions` -/

variable {P : Programme} {E : Euclid P}

/-- The functions of `SeparatedWords` are smooth at pairwise different points. This is an intermediate statement: `Glue3.lean` proves it from `WordRotationO` and
`OrderedKernel`. Taken as a leaf beside `SeparatedWords` it would be the other half of Lemma 2 (b).
[OA overlap_schedule_operators_dec26.md §5, Lemma 2 (b), l.435-437: "are the integrals of `∏ f_i(x_i)` with a function `S_{V_1…V_n}(x_1,…,x_n)` that is real analytic
for pairwise different points". The note proves this for `e = 0` (l.426).] -/
def SmoothPoints (E : Euclid P) : Prop := ∀ s k V, ContDiffOn ℝ ∞ (fun x => E.G s k x V) {x | Injective x}

/-- Not a choice, since `par` is the rotation by 2π: the clause `full_turn` of the leaf `RotationsOnLabels`. The parity of a label in the limit is its parity on the lattice, modulo labels whose field is 0.
[OA overlap_schedule_symmetry_dec26.md, Theorem 2 (b), l.119-120: "`D(-1)=(-1)^b` on parity `b`"] -/
def ParityIsLattice (E : Euclid P) : Prop := ∀ s V, lpar V - (E.o s).par V ∈ null (E.G s)

theorem sp_perm {k : ℕ} {f : Fin k → Test} (h : Sp f) (σ : Equiv.Perm (Fin k)) : Sp (f ∘ σ) :=
  ⟨fun _ => h.1 _, fun _ _ n => h.2 _ _ fun e => n (σ.injective e)⟩

theorem int_perm {k : ℕ} (g : (Fin k → E4) → ℂ) (f : Fin k → Test) (σ : Equiv.Perm (Fin k)) (hσ : ∀ j, σ (σ j) = j) :
    ∫ x : Fin k → E4, g (x ∘ σ) * ∏ j, f j (x j) = ∫ x : Fin k → E4, g x * ∏ j, (f ∘ σ) j (x j) := by
  rw [← (volume_measurePreserving_piCongrLeft (fun _ : Fin k => E4) σ).integral_comp' (g := fun x : Fin k → E4 => g (x ∘ σ) * ∏ j, f j (x j))]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have e : ∀ j, (MeasurableEquiv.piCongrLeft (fun _ : Fin k => E4) σ) x j = x (σ j) := fun j => by
    conv_lhs => rw [← hσ j]
    exact Equiv.piCongrLeft_apply_apply (fun _ : Fin k => E4) σ x (σ j)
  beta_reduce
  congr 1
  · congr 1; funext j; simp only [comp_apply, e, hσ]
  · simp only [e]
    refine (Equiv.prod_comp σ _).symm.trans (Finset.prod_congr rfl fun j _ => ?_)
    simp only [comp_apply, hσ]

/-- The signs of the statistics go from the lattice to the functions. -/
theorem point_exchange (sw : SeparatedWords P E) (sm : SmoothPoints E) (s : Selection P.R) {k : ℕ} {a b : Fin k} (ab : a.val + 1 = b.val)
    (V : Fin k → Label) {t : ℂ}
    (h : ∀ f : Fin k → Test, ∀ i N U, P.R.field i N (V b) (f b) U * P.R.field i N (V a) (f a) U -
      t • (P.R.field i N (V a) (f a) U * P.R.field i N (V b) (f b) U) ∈ Exchange.null _) {x : Fin k → E4} (hx : Injective x) :
    E.G s k (x ∘ Equiv.swap a b) (V ∘ Equiv.swap a b) = t * E.G s k x V := by
  have c1 : ContinuousOn (fun x : Fin k → E4 => E.G s k (x ∘ Equiv.swap a b) (V ∘ Equiv.swap a b)) {x | Injective x} :=
    (sm s k _).continuousOn.comp (by fun_prop) fun x hx => hx.comp (Equiv.injective _)
  have c2 : ContinuousOn (fun x : Fin k → E4 => t * E.G s k x V) {x | Injective x} := continuousOn_const.mul (sm s k V).continuousOn
  refine sub_eq_zero.1 (zero_of_sep (c1.sub c2) (fun f hf => ?_) hx)
  simp only [Pi.sub_apply, sub_mul]
  rw [integral_sub (dens_int c1 hf) (dens_int c2 hf), int_perm (fun x => E.G s k x (V ∘ Equiv.swap a b)) f _ (Equiv.swap_apply_self a b)]
  simp only [mul_assoc]
  rw [integral_const_mul]
  have u := sw s k (V ∘ Equiv.swap a b) _ (sp_perm hf (Equiv.swap a b))
  have v := sw s k V f hf
  simp only [corr_exchange _ _ ab V f (h f _ _)] at u
  refine sub_eq_zero.2 (eq_of_tiny (iterLim_const _) (iterLim_const _) fun ε ε0 => ?_)
  have p : 0 < ε / 2 / (‖t‖ + 1) := by positivity
  filter_upwards [u _ (half_pos ε0), v _ p] with i u v
  filter_upwards [u, v] with N u v
  set I := ∫ x : Fin k → E4, E.G s k x V * ∏ j, f j (x j)
  set C := P.R.corr (s.p i) (s.c N) V f
  set J := ∫ x : Fin k → E4, E.G s k x (V ∘ Equiv.swap a b) * ∏ j, (f ∘ Equiv.swap a b) j (x j)
  have w : ‖t * (C - I)‖ ≤ ε / 2 := by
    rw [norm_mul]
    calc _ ≤ (‖t‖ + 1) * (ε / 2 / (‖t‖ + 1)) := by gcongr; linarith
      _ = _ := by field_simp; ring
  calc ‖J - t * I‖ = ‖t * (C - I) - (t * C - J)‖ := by congr 1; ring
    _ ≤ _ := norm_sub_le _ _
    _ < ε := by linarith

/-- **`PointFunctions`** from `SeparatedWords`, smoothness, and the exchange of fields on the lattice. No estimate and no vacuum energy are used in this step. -/
theorem pointFunctions (sw : SeparatedWords P E) (sm : SmoothPoints E) (cov : Covariant P.R) (par : ParityIsLattice E) : PointFunctions P E := by
  intro s
  have half : ∀ V, evenPart V - (1 / 2 : ℂ) • (V + (E.o s).par V) ∈ null (E.G s) := fun V => by
    convert (null (E.G s)).smul_mem (1 / 2 : ℂ) (par s V) using 1
    rw [evenPart]; module
  refine ⟨fun V f => ?_, sm s, fun k V f hf => ?_, fun k i j ij V x hx hV => ?_, fun k i j ij V x hx hV hV' => ?_⟩
  · refine (iterLim_S s V (f := f) ⟨fun j => j.elim0, fun j => j.elim0⟩).unique ?_
    have e : (fun i N => P.R.corr (s.p i) (s.c N) V f) = fun _ _ => 1 := by
      funext i N
      simp only [Renormalization.corr, List.ofFn_zero, List.prod_nil]
      exact expect_const (vac_ne P.tr _ _) 1
    rw [e]; exact iterLim_const _
  · have hs := sp_of_ordered hf
    exact eq_of_tiny (iterLim_S s V hf) (iterLim_const _) (sw s k V f hs)
  · have n : i ≠ j := fun e => by subst e; omega
    set W := update V i (evenPart (V i)) with hW
    have m : ∀ c, V c - W c ∈ null (E.G s) := fun c => by
      by_cases e : c = i
      · subst e
        have := (null (E.G s)).neg_mem (half (V c))
        rw [hV] at this
        convert this using 1
        rw [hW, update_self]; module
      · rw [hW, update_of_ne e, sub_self]; exact zero_mem _
    rw [point_mod (hx.comp (Equiv.injective _)) (V := V ∘ Equiv.swap i j) (V' := W ∘ Equiv.swap i j) fun c => m _, point_mod hx m,
      point_exchange sw sm s ij W (t := 1) (fun f a b U => ?_) hx, one_mul]
    have := (field_par cov a b (V := W i) (f i) U).1 (by rw [hW, update_self]; exact par_even _)
    have := Exchange.even_comm this (P.R.field a b (W j) (f j) U)
    rw [one_smul, ← neg_sub]; exact neg_mem this
  · have n : i ≠ j := fun e => by subst e; omega
    set W := update (update V i (V i - evenPart (V i))) j (V j - evenPart (V j)) with hW
    have Wj : W j = V j - evenPart (V j) := update_self ..
    have Wi : W i = V i - evenPart (V i) := by rw [hW, update_of_ne n, update_self]
    have m0 : ∀ U, (E.o s).par U = -U → U - (U - evenPart U) ∈ null (E.G s) := fun U hU => by
      have := half U
      rw [hU, add_neg_cancel, smul_zero, sub_zero] at this
      rwa [sub_sub_cancel]
    have m : ∀ c, V c - W c ∈ null (E.G s) := fun c => by
      by_cases e : c = j
      · subst e; rw [Wj]; exact m0 _ hV'
      · by_cases e' : c = i
        · subst e'; rw [Wi]; exact m0 _ hV
        · rw [hW, update_of_ne e, update_of_ne e', sub_self]; exact zero_mem _
    rw [point_mod (hx.comp (Equiv.injective _)) (V := V ∘ Equiv.swap i j) (V' := W ∘ Equiv.swap i j) fun c => m _, point_mod hx m,
      point_exchange sw sm s ij W (t := -1) (fun f a b U => ?_) hx, neg_one_mul]
    exact Exchange.odd_comm ((field_par cov a b (V := W j) (f j) U).2 (by rw [Wj]; exact par_odd _))
      ((field_par cov a b (V := W i) (f i) U).2 (by rw [Wi]; exact par_odd _))

end LatticeDag.Split
