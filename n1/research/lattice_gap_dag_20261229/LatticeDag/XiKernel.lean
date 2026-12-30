import LatticeDag.FieldNodes
import LatticeDag.XiTransfer

/-!
# A functional with a smooth kernel obeys the local rules

`K k x V` are correlation functions at pairwise different Euclidean points, for labels of a theory `T`. `Clauses` lists what
`FieldNodes` gives for the limit of A. From it this file proves the clauses `rules`, `rotate` and `separating` of
`LatticeGap.Xi.EuclideanVacuum` for every functional `ω` with the kernel `K` (`Rep`). There is no lattice and no leaf here.
-/

noncomputable section

open scoped Topology SchwartzMap ComplexConjugate
open MeasureTheory Filter Complex Matrix GoT GoT.Theory LatticeGap LatticeGap.Xi Function

namespace LatticeDag.Xi

/-- Correlation functions at points, for labels in `L`. -/
abbrev Ker (L : Type) [AddCommGroup L] [Module ℂ L] := ∀ k : ℕ, (Fin k → E4) → MultilinearMap ℂ (fun _ : Fin k => L) ℂ

variable {T : Theory}

/-- The properties of the correlation functions at different points. -/
structure Clauses (T : Theory) (K : Ker T.L) : Prop where
  empty : ∀ x V, K 0 x V = 1
  smooth : ∀ k V, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => K k x V) {x | Injective x}
  even : ∀ k (i j : Fin k), i.val + 1 = j.val → ∀ V x, Injective x → T.par (V i) = V i →
    K k (x ∘ Equiv.swap i j) (V ∘ Equiv.swap i j) = K k x V
  odd : ∀ k (i j : Fin k), i.val + 1 = j.val → ∀ V x, Injective x → T.par (V i) = -V i →
    T.par (V j) = -V j → K k (x ∘ Equiv.swap i j) (V ∘ Equiv.swap i j) = -K k x V
  trans : ∀ k (y : E4) x V, Injective x → K k (fun j => x j + y) V = K k x V
  rot : ∀ k (A B : SL2), A.1 ∈ unitary M2 → B.1 ∈ unitary M2 → ∀ x x' : Fin k → E4, Injective x →
    (∀ j, euc (x' j) = A.1 * euc (x j) * B.1ᵀ) → ∀ V, K k x' (fun j => T.rot (A, B) (V j)) = K k x V
  der : ∀ k (j : Fin k) V x μ, Injective x →
    HasDerivAt (fun t : ℝ => K k (update x j (x j + t • EuclideanSpace.single μ (1 : ℝ))) V)
      (K k x (update V j (T.der μ (V j)))) 0
  sep : ∀ V, V ≠ 0 → ∃ k, ∃ (i : Fin k) (V' : Fin k → T.L) (x : Fin k → E4), Injective x ∧ K k x (update V' i V) ≠ 0

/-- Compact disjoint supports, for a tuple. -/
def Sp {k : ℕ} (f : Fin k → Test) : Prop :=
  (∀ j, HasCompactSupport (f j)) ∧ ∀ i j, i ≠ j → Disjoint (tsupport (f i)) (tsupport (f j))

/-- `ω` has the kernel `K` on separated words. -/
def Rep (K : Ker T.L) (ω : Word T.L → ℂ) : Prop :=
  ∀ k (w : Fin k → T.L × Test), Sp (fun j => (w j).2) →
    ω (List.ofFn w) = ∫ x : Fin k → E4, K k x (fun j => (w j).1) * ∏ j, (w j).2 (x j)

/-! ## Lists and tuples -/

theorem split1 {α : Type*} (l₁ l₂ : List α) (p₀ : α) : ∃ (k : ℕ) (j : Fin k) (w : Fin k → α),
    ∀ p, l₁ ++ p :: l₂ = List.ofFn (update w j p) := by
  induction l₁ with
  | nil =>
    refine ⟨l₂.length + 1, 0, Fin.cons p₀ l₂.get, fun p => ?_⟩
    rw [Fin.update_cons_zero, List.ofFn_cons, List.ofFn_get]; rfl
  | cons a l₁ ih =>
    obtain ⟨k, j, w, h⟩ := ih
    refine ⟨k + 1, j.succ, Fin.cons a w, fun p => ?_⟩
    rw [← Fin.cons_update, List.ofFn_cons, ← h p]; rfl

theorem split2 {α : Type*} (l₁ l₂ : List α) (p₀ : α) : ∃ (k : ℕ) (i j : Fin k) (w : Fin k → α), i.val + 1 = j.val ∧
    ∀ p q, l₁ ++ p :: q :: l₂ = List.ofFn (update (update w i p) j q) := by
  induction l₁ with
  | nil =>
    refine ⟨l₂.length + 1 + 1, 0, (0 : Fin (l₂.length + 1)).succ, Fin.cons p₀ (Fin.cons p₀ l₂.get), rfl, fun p q => ?_⟩
    rw [Fin.update_cons_zero, ← Fin.cons_update, Fin.update_cons_zero, List.ofFn_cons, List.ofFn_cons, List.ofFn_get]; rfl
  | cons a l₁ ih =>
    obtain ⟨k, i, j, w, e, h⟩ := ih
    refine ⟨k + 1, i.succ, j.succ, Fin.cons a w, by simp [e], fun p q => ?_⟩
    rw [← Fin.cons_update, ← Fin.cons_update, List.ofFn_cons, ← h p q]; rfl

theorem forall₂_fn {α β : Type*} {R : α → β → Prop} : ∀ {k : ℕ} (w : Fin k → α) (l' : List β),
    List.Forall₂ R (List.ofFn w) l' → ∃ w' : Fin k → β, l' = List.ofFn w' ∧ ∀ j, R (w j) (w' j)
  | 0, w, l', h => by
    rw [List.ofFn_zero, List.forall₂_nil_left_iff] at h
    exact ⟨Fin.elim0, by simp [h], fun j => j.elim0⟩
  | k + 1, w, l', h => by
    rw [List.ofFn_succ, List.forall₂_cons_left_iff] at h
    obtain ⟨b, l, hb, hl, rfl⟩ := h
    obtain ⟨w', rfl, hw⟩ := forall₂_fn _ _ hl
    exact ⟨Fin.cons b w', by simp [List.ofFn_cons], fun j => Fin.cases hb hw j⟩

theorem sepA_ofFn {k : ℕ} (f : Fin k → Test) : SepA (List.ofFn f) ↔ Sp f := by
  unfold SepA Sp
  rw [List.pairwise_ofFn]
  refine and_congr (by simp [List.mem_ofFn]) ⟨fun h i j n => ?_, fun h i j l => h i j l.ne⟩
  rcases lt_or_gt_of_ne n with l | l
  · exact h l
  · exact (h l).symm

theorem sepA_tests {L : Type} {k : ℕ} (w : Fin k → L × Test) : SepA (tests (List.ofFn w)) ↔ Sp fun j => (w j).2 := by
  rw [tests, List.map_ofFn, sepA_ofFn]; rfl

/-! ## Integrals -/

theorem injective_open (k : ℕ) : IsOpen {x : Fin k → E4 | Injective x} := by
  have : {x : Fin k → E4 | Injective x} = ⋂ i, ⋂ j, {x | i ≠ j → x i ≠ x j} := by
    ext x; simp [Injective, not_imp_not]
  rw [this]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
  by_cases e : i = j
  · simp [e]
  · simpa [e] using isOpen_ne_fun (continuous_apply i) (continuous_apply j)

/-- The product of the supports. -/
def box {k : ℕ} (f : Fin k → Test) : Set (Fin k → E4) := Set.pi Set.univ fun j => tsupport (f j)

theorem box_compact {k : ℕ} {f : Fin k → Test} (h : Sp f) : IsCompact (box f) :=
  isCompact_univ_pi fun j => (h.1 j).isCompact

theorem box_inj {k : ℕ} {f : Fin k → Test} (h : Sp f) : box f ⊆ {x | Injective x} := fun x hx i j e => by
  by_contra n
  have a := hx i trivial
  have b := hx j trivial
  beta_reduce at a b
  rw [e] at a
  exact Set.disjoint_left.1 (h.2 i j n) a b

theorem prod_out {k : ℕ} {f : Fin k → Test} {x : Fin k → E4} (hx : x ∉ box f) : ∏ j, f j (x j) = 0 := by
  by_contra n
  exact hx fun j _ => subset_tsupport _ (Finset.prod_ne_zero_iff.1 n j (Finset.mem_univ j))

theorem prod_noninj {k : ℕ} {f : Fin k → Test} (h : Sp f) {x : Fin k → E4} (hx : ¬ Injective x) :
    ∏ j, f j (x j) = 0 := prod_out fun m => hx (box_inj h m)

theorem prod_smooth {k : ℕ} (f : Fin k → Test) : ContDiff ℝ (⊤ : ℕ∞) fun x : Fin k → E4 => ∏ j, f j (x j) :=
  contDiff_prod fun j _ => ((f j).smooth ⊤).comp (contDiff_apply ℝ E4 j)

section kernel
variable {K : Ker T.L} (h : Clauses T K)
include h

theorem dens_integrable {k : ℕ} (V : Fin k → T.L) {f : Fin k → Test} (hf : Sp f) :
    Integrable fun x : Fin k → E4 => K k x V * ∏ j, f j (x j) := by
  refine (integrableOn_iff_integrable_of_support_subset (s := box f) fun x hx => ?_).mp ?_
  · by_contra n
    exact hx (by beta_reduce; rw [prod_out n, mul_zero])
  · refine ContinuousOn.integrableOn_compact (box_compact hf) ?_
    exact ((h.smooth k V).continuousOn.mono (box_inj hf)).mul (prod_smooth f).continuous.continuousOn

theorem dens_smooth {k : ℕ} (V : Fin k → T.L) {f : Fin k → Test} (hf : Sp f) :
    ContDiff ℝ (⊤ : ℕ∞) fun x : Fin k → E4 => K k x V * ∏ j, f j (x j) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : Injective x
  · exact ((h.smooth k V).contDiffAt ((injective_open k).mem_nhds hx)).mul (prod_smooth f).contDiffAt
  · have : (fun x : Fin k → E4 => K k x V * ∏ j, f j (x j)) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(box_compact hf).isClosed.isOpen_compl.mem_nhds fun m => hx (box_inj hf m)] with y hy
      rw [prod_out hy, mul_zero]
    exact contDiffAt_const.congr_of_eventuallyEq this

/-! ## Rules -/

variable {ω : Word T.L → ℂ} (r : Rep K ω)
include r

omit h in
theorem rep_upd {k : ℕ} (w : Fin k → T.L × Test) (j : Fin k) (V : T.L) (f : Test)
    (hs : Sp (update (fun i => (w i).2) j f)) :
    ω (List.ofFn (update w j (V, f))) =
      ∫ x : Fin k → E4, K k x (update (fun i => (w i).1) j V) * ∏ i, update (fun i => (w i).2) j f i (x i) := by
  have e1 : (fun i => (update w j (V, f) i).1) = update (fun i => (w i).1) j V := by
    funext i; by_cases e : i = j
    · subst e; simp
    · simp [e]
  have e2 : (fun i => (update w j (V, f) i).2) = update (fun i => (w i).2) j f := by
    funext i; by_cases e : i = j
    · subst e; simp
    · simp [e]
  have e3 : ∀ i, (update w j (V, f) i).2 = update (fun i => (w i).2) j f i := fun i => congrFun e2 i
  rw [r k _ (by rw [e2]; exact hs)]
  simp only [e1, e3]

omit h r in
theorem sp_of {k : ℕ} {w : Fin k → T.L × Test} {j : Fin k} {V : T.L} {f : Test}
    (hs : SepA (tests (List.ofFn (update w j (V, f))))) : Sp (update (fun i => (w i).2) j f) := by
  rw [sepA_tests] at hs
  convert hs using 1
  funext i; by_cases e : i = j
  · subst e; simp
  · simp [e]

omit h in
theorem rep_perm {k : ℕ} {i j : Fin k} (w : Fin k → T.L × Test) (hs : Sp fun a => (w a).2)
    (c : ℂ) (hc : ∀ x, Injective x → K k (x ∘ Equiv.swap i j) ((fun a => (w a).1) ∘ Equiv.swap i j) =
      c * K k x fun a => (w a).1) : ω (List.ofFn (w ∘ Equiv.swap i j)) = c * ω (List.ofFn w) := by
  have hs' : Sp fun a => ((w ∘ Equiv.swap i j) a).2 :=
    ⟨fun a => hs.1 _, fun a b n => hs.2 _ _ ((Equiv.swap i j).injective.ne n)⟩
  rw [r _ _ hs, r _ _ hs', ← integral_const_mul,
    ← (volume_measurePreserving_piCongrLeft (fun _ : Fin k => E4) (Equiv.swap i j)).integral_comp'
      (g := fun x : Fin k → E4 => K k x (fun a => ((w ∘ Equiv.swap i j) a).1) * ∏ a, ((w ∘ Equiv.swap i j) a).2 (x a))]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have e : MeasurableEquiv.piCongrLeft (fun _ : Fin k => E4) (Equiv.swap i j) x = x ∘ Equiv.swap i j := by
    funext a
    have := Equiv.piCongrLeft_apply_apply (fun _ : Fin k => E4) (Equiv.swap i j) x (Equiv.swap i j a)
    rw [Equiv.swap_apply_self] at this
    exact this
  beta_reduce
  rw [e]
  have p : ∏ a, ((w ∘ Equiv.swap i j) a).2 ((x ∘ Equiv.swap i j) a) = ∏ a, (w a).2 (x a) :=
    Equiv.prod_comp (Equiv.swap i j) fun a => (w a).2 (x a)
  rw [p]
  by_cases hx : Injective x
  · rw [← mul_assoc, ← hc x hx]; rfl
  · rw [prod_noninj hs hx]; simp

omit h r in
theorem swap_update {k : ℕ} {i j : Fin k} (n : i ≠ j) {α : Type*} (w : Fin k → α) (p q : α) :
    update (update w i q) j p = update (update w i p) j q ∘ Equiv.swap i j := by
  funext a
  change _ = update (update w i p) j q (Equiv.swap i j a)
  by_cases h1 : a = i
  · rw [h1, Equiv.swap_apply_left, update_self, update_of_ne n, update_self]
  by_cases h2 : a = j
  · rw [h2, Equiv.swap_apply_right, update_self, update_of_ne n, update_self]
  rw [Equiv.swap_apply_of_ne_of_ne h1 h2, update_of_ne h2, update_of_ne h1, update_of_ne h2, update_of_ne h1]

omit r in
theorem int_deriv {k : ℕ} (V : Fin k → T.L) (f : Fin k → Test) (hf : Sp f) (j : Fin k) (μ : Fin 4) :
    ∫ x : Fin k → E4, K k x (update V j (T.der μ (V j))) * ∏ i, f i (x i) =
      -∫ x : Fin k → E4, K k x V * ∏ i, update f j (partialT μ (f j)) i (x i) := by
  let v : Fin k → E4 := Pi.single j (EuclideanSpace.single μ (1 : ℝ))
  let u : (Fin k → E4) → ℂ := fun x => K k x V * ∏ i, f i (x i)
  have su : ContDiff ℝ (⊤ : ℕ∞) u := dens_smooth h V hf
  have hf' : Sp (update f j (partialT μ (f j))) := by
    have s : ∀ i, tsupport (update f j (partialT μ (f j)) i) ⊆ tsupport (f i) := fun i => by
      by_cases e : i = j
      · subst e; simpa using partial_support μ (f i)
      · simp [e]
    exact ⟨fun i => (hf.1 i).of_isClosed_subset (isClosed_tsupport _) (s i),
      fun a b n => (hf.2 a b n).mono (s a) (s b)⟩
  have cu : HasCompactSupport u := HasCompactSupport.intro (box_compact hf) fun x hx => by
    simp only [u, prod_out hx, mul_zero]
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
  have d : ∀ x, fderiv ℝ u x v = K k x (update V j (T.der μ (V j))) * ∏ i, f i (x i) +
      K k x V * ∏ i, update f j (partialT μ (f j)) i (x i) := by
    intro x
    by_cases hx : x ∈ box f
    · have ix := box_inj hf hx
      have line : ∀ t : ℝ, x + t • v = update x j (x j + t • EuclideanSpace.single μ (1 : ℝ)) := fun t => by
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
      have h2 := h.der k j V x μ ix
      have h3 : HasDerivAt (fun t : ℝ => ∏ i, f i (update x j (x j + t • EuclideanSpace.single μ (1 : ℝ)) i))
          (∏ i, update f j (partialT μ (f j)) i (x i)) 0 := by
        have p : ∀ t : ℝ, ∏ i, f i (update x j (x j + t • EuclideanSpace.single μ (1 : ℝ)) i) =
            f j (x j + t • EuclideanSpace.single μ (1 : ℝ)) * ∏ i ∈ Finset.univ.erase j, f i (x i) := fun t => by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), update_self]
          congr 1
          exact Finset.prod_congr rfl fun i hi => by rw [update_of_ne (Finset.ne_of_mem_erase hi)]
        have q : ∏ i, update f j (partialT μ (f j)) i (x i) =
            partialT μ (f j) (x j) * ∏ i ∈ Finset.univ.erase j, f i (x i) := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), update_self]
          congr 1
          exact Finset.prod_congr rfl fun i hi => by rw [update_of_ne (Finset.ne_of_mem_erase hi)]
        simp only [p]
        rw [q]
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
    · have hx' : x ∉ box (update f j (partialT μ (f j))) := fun m => hx fun i _ => by
        have := m i trivial
        by_cases e : i = j
        · subst e; simp only [update_self] at this; exact partial_support μ _ this
        · simpa [e] using this
      have : u =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [(box_compact hf).isClosed.isOpen_compl.mem_nhds hx] with y hy
        simp only [u, prod_out hy, mul_zero]
      rw [this.fderiv_eq, prod_out hx, prod_out hx']; simp
  simp only [d] at z
  rw [integral_add (dens_integrable h _ hf) (dens_integrable h _ hf')] at z
  linear_combination z

omit h r in
theorem prod_upd {k : ℕ} (F : Fin k → Test) (j : Fin k) (g : Test) (x : Fin k → E4) :
    ∏ i, update F j g i (x i) = g (x j) * ∏ i ∈ Finset.univ.erase j, F i (x i) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), update_self]
  congr 1
  exact Finset.prod_congr rfl fun i hi => by rw [update_of_ne (Finset.ne_of_mem_erase hi)]

omit h r in
theorem sp_add {k : ℕ} {F : Fin k → Test} {j : Fin k} {f g : Test} (c : ℂ) (hf : Sp (update F j f))
    (hg : Sp (update F j g)) : Sp (update F j (c • f + g)) := by
  have s : tsupport (c • f + g : Test) ⊆ tsupport f ∪ tsupport g :=
    closure_minimal (fun x hx => by
      by_contra n
      rw [Set.mem_union, not_or] at n
      exact hx (by simp [image_eq_zero_of_nmem_tsupport n.1, image_eq_zero_of_nmem_tsupport n.2]))
      ((isClosed_tsupport _).union (isClosed_tsupport _))
  refine ⟨fun i => ?_, fun a b n => ?_⟩
  · by_cases e : i = j
    · subst e
      have a := hf.1 i; have b := hg.1 i
      rw [update_self] at a b ⊢
      exact (a.isCompact.union b.isCompact).of_isClosed_subset (isClosed_tsupport _) s
    · have := hf.1 i; rwa [update_of_ne e] at this ⊢
  · have a1 := hf.2 a b n; have b1 := hg.2 a b n
    by_cases e : a = j
    · subst e
      rw [update_self, update_of_ne n.symm] at a1 b1 ⊢
      exact (Set.disjoint_union_left.2 ⟨a1, b1⟩).mono_left s
    · by_cases e' : b = j
      · subst e'
        rw [update_self, update_of_ne e] at a1 b1 ⊢
        exact (Set.disjoint_union_right.2 ⟨a1, b1⟩).mono_right s
      · rwa [update_of_ne e, update_of_ne e'] at a1 ⊢

omit h r in
/-- An open set with compact closure is the support of a test function. -/
theorem exists_support {U : Set E4} (hU : IsOpen U) (c : IsCompact (closure U)) : ∃ g : Test, tsupport g = closure U := by
  obtain ⟨g, e, s, -⟩ := hU.exists_smooth_support_eq
  have e' : support (fun x => (g x : ℂ)) = U := by rw [← e]; ext x; simp
  have cs : HasCompactSupport fun x => (g x : ℂ) := by
    change IsCompact (closure (support fun x => (g x : ℂ))); rwa [e']
  refine ⟨cs.toSchwartzMap (Complex.ofRealCLM.contDiff.comp s), ?_⟩
  change closure (support fun x => (g x : ℂ)) = _
  rw [e']

/-- **Rules from the kernel.** -/
theorem rules : Rules T SepA ω where
  one := by
    have := r 0 Fin.elim0 ⟨fun j => j.elim0, fun j => j.elim0⟩
    rw [List.ofFn_zero] at this
    rw [this]
    simp [h.empty, volume_pi, Measure.pi_of_empty, Measure.real]
  label l₁ l₂ V W c f hs := by
    obtain ⟨k, j, w, e⟩ := split1 l₁ l₂ (V, f)
    rw [e] at hs
    have s := sp_of hs
    rw [e, e, e, rep_upd r _ _ _ _ s, rep_upd r _ _ _ _ s, rep_upd r _ _ _ _ s, ← integral_const_mul,
      ← integral_add ((dens_integrable h _ s).const_mul c) (dens_integrable h _ s)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    beta_reduce
    rw [MultilinearMap.map_update_add, MultilinearMap.map_update_smul, smul_eq_mul]; ring
  test l₁ l₂ V c f g hf hg := by
    obtain ⟨k, j, w, e⟩ := split1 l₁ l₂ (V, f)
    rw [e] at hf hg
    have s := sp_of hf
    have s' := sp_of hg
    rw [e, e, e, rep_upd r _ _ _ _ s, rep_upd r _ _ _ _ s', rep_upd r _ _ _ _ (sp_add c s s'), ← integral_const_mul,
      ← integral_add ((dens_integrable h _ s).const_mul c) (dens_integrable h _ s')]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    beta_reduce
    rw [prod_upd, prod_upd, prod_upd, SchwartzMap.add_apply, SchwartzMap.smul_apply, smul_eq_mul]; ring
  even l₁ l₂ V W f g hs hV := by
    obtain ⟨k, i, j, w, ij, e⟩ := split2 l₁ l₂ (V, f)
    have n : i ≠ j := fun q => by subst q; omega
    rw [e] at hs
    rw [e, e, swap_update n w (V, f) (W, g)]
    have := rep_perm r (i := i) (j := j) (update (update w i (V, f)) j (W, g)) ((sepA_tests _).1 hs) 1 fun x hx => by
      rw [one_mul]
      exact h.even k i j ij _ x hx (by rw [update_of_ne n, update_self]; exact hV)
    rw [one_mul] at this
    exact this.symm
  odd l₁ l₂ V W f g hs hV hW := by
    obtain ⟨k, i, j, w, ij, e⟩ := split2 l₁ l₂ (V, f)
    have n : i ≠ j := fun q => by subst q; omega
    rw [e] at hs
    rw [e, e, swap_update n w (V, f) (W, g)]
    have := rep_perm r (i := i) (j := j) (update (update w i (V, f)) j (W, g)) ((sepA_tests _).1 hs) (-1) fun x hx => by
      rw [neg_one_mul]
      exact h.odd k i j ij _ x hx (by rw [update_of_ne n, update_self]; exact hV)
        (by rw [update_self]; exact hW)
    rw [this, neg_one_mul, neg_neg]
  der l₁ l₂ V μ f hs := by
    obtain ⟨k, j, w, e⟩ := split1 l₁ l₂ (V, f)
    rw [e] at hs
    have s := sp_of hs
    have s' : Sp (update (fun i => (w i).2) j (partialT μ f)) := by
      have t : ∀ i, tsupport (update (fun i => (w i).2) j (partialT μ f) i) ⊆ tsupport (update (fun i => (w i).2) j f i) :=
        fun i => by
          by_cases e : i = j
          · subst e; rw [update_self, update_self]; exact partial_support μ f
          · rw [update_of_ne e, update_of_ne e]
      exact ⟨fun i => (s.1 i).of_isClosed_subset (isClosed_tsupport _) (t i), fun a b n => (s.2 a b n).mono (t a) (t b)⟩
    rw [e, e, rep_upd r _ _ _ _ s, rep_upd r _ _ _ _ s']
    have := int_deriv h (update (fun i => (w i).1) j V) (update (fun i => (w i).2) j f) s j μ
    simpa only [update_self, update_idem] using this
  translate v l l' hl hs hs' := by
    obtain ⟨w', rfl, hw⟩ := forall₂_fn l.get l' (by rwa [List.ofFn_get])
    have s := (sepA_tests l.get).1 (by rwa [List.ofFn_get])
    have s' := (sepA_tests _).1 hs'
    rw [← congrArg ω (List.ofFn_get l), r _ _ s, r _ _ s', ← integral_add_right_eq_self _ (fun _ : Fin l.length => v)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    beta_reduce
    have p : ∏ j, (w' j).2 ((x + fun _ : Fin l.length => v) j) = ∏ j, (l.get j).2 (x j) := Finset.prod_congr rfl fun j _ => (hw j).2 (x j)
    have q : (fun j => (w' j).1) = fun j => (l.get j).1 := funext fun j => (hw j).1
    rw [p, q]
    by_cases hx : Injective x
    · congr 1; exact h.trans _ v x _ hx
    · rw [prod_noninj s hx, mul_zero, mul_zero]
  bound k V Kc hK hd := by
    let L : Fin k → Set E4 := fun j => closure (interior (Kc j))
    have LK : ∀ j, L j ⊆ Kc j := fun j => closure_minimal interior_subset (hK j).isClosed
    have cL : ∀ j, IsCompact (L j) := fun j => (hK j).of_isClosed_subset isClosed_closure (LK j)
    choose g hg using fun j => exists_support (U := interior (Kc j)) isOpen_interior (cL j)
    have sg : Sp g := (sepA_ofFn g).1 (hd g fun j => (hg j).subset.trans (LK j))
    have bx : box g = Set.pi Set.univ L := by exact Set.pi_congr rfl fun j _ => hg j
    have cc : ContinuousOn (fun x => K k x V) (box g) := (h.smooth k V).continuousOn.mono (box_inj sg)
    obtain ⟨M, hM⟩ := (box_compact sg).exists_bound_of_continuousOn cc
    refine ⟨max M 0 * (volume (box g)).toReal, {(0, 0)}, fun f hf => ?_⟩
    have fL : ∀ j, tsupport (f j) ⊆ L j := fun j => by
      refine closure_mono (interior_maximal ((subset_tsupport _).trans (hf j)) ?_)
      exact (f j).continuous.isOpen_support
    have sf : Sp f := ⟨fun j => (cL j).of_isClosed_subset (isClosed_tsupport _) (fL j), fun a b n =>
      (sg.2 a b n).mono ((fL a).trans (hg a).symm.subset) ((fL b).trans (hg b).symm.subset)⟩
    have bf : box f ⊆ box g := by rw [bx]; exact Set.pi_mono fun j _ => fL j
    rw [r k (fun j => (V j, f j)) sf, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := box g) fun x hx => by
      rw [prod_out fun m => hx (bf m), mul_zero]]
    refine (norm_setIntegral_le_of_norm_le_const (C := max M 0 * ∏ j, (({(0, 0)} : Finset (ℕ × ℕ)).sup
      (schwartzSeminormFamily ℂ E4 ℂ)) (f j)) (box_compact sg).measure_lt_top fun x hx => ?_).trans (le_of_eq ?_)
    · rw [norm_mul, norm_prod]
      refine mul_le_mul ((hM x hx).trans (le_max_left _ _)) (Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun j _ => ?_)
        (Finset.prod_nonneg fun _ _ => norm_nonneg _) (le_max_right _ _)
      rw [Finset.sup_singleton]
      exact SchwartzMap.norm_le_seminorm ℂ (f j) (x j)
    · rw [Measure.real]; ring

/-! ## Rotations -/

omit h r in
/-- `x ↦ A x Bᵀ` for unitary `A, B`. -/
theorem exists_rotation (A B : SL2) (hA : A.1 ∈ unitary M2) (hB : B.1 ∈ unitary M2) :
    ∃ R : E4 ≃ₗᵢ[ℝ] E4, ∀ x, euc (R x) = A.1 * euc x * B.1ᵀ := by
  -- the matrices of points
  have shape (S : SL2) (hS : S.1 ∈ unitary M2) : S.1 1 1 = conj (S.1 0 0) ∧ S.1 1 0 = -conj (S.1 0 1) := by
    have a : star S.1 = S.1.adjugate := by
      have h1 : star S.1 * S.1 = 1 := (unitary.mem_iff.mp hS).1
      have h2 : S.1 * S.1.adjugate = 1 := by rw [Matrix.mul_adjugate, S.2, one_smul]
      calc star S.1 = star S.1 * (S.1 * S.1.adjugate) := by rw [h2, mul_one]
        _ = S.1.adjugate := by rw [← mul_assoc, h1, one_mul]
    have a0 := congrFun (congrFun a 0) 0
    have a1 := congrFun (congrFun a 1) 0
    simp [Matrix.star_apply, Matrix.adjugate_fin_two] at a0 a1
    exact ⟨a0.symm, by rw [a1]; ring⟩
  let co : M2 → E4 := fun M => (WithLp.equiv 2 (Fin 4 → ℝ)).symm ![(M 0 0).re, -(M 0 1).im, -(M 0 1).re, -(M 0 0).im]
  have euc_co (M : M2) (h1 : M 1 1 = conj (M 0 0)) (h2 : M 1 0 = -conj (M 0 1)) : euc (co M) = M := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [euc, tm, pauli, co, Fin.sum_univ_four, Matrix.sum_apply, h1, h2, Complex.ext_iff]
  have e11 (x : E4) : euc x 1 1 = conj (euc x 0 0) := by
    simp [euc, tm, pauli, Fin.sum_univ_four, Matrix.sum_apply, Complex.ext_iff]
  have e10 (x : E4) : euc x 1 0 = -conj (euc x 0 1) := by
    simp [euc, tm, pauli, Fin.sum_univ_four, Matrix.sum_apply, Complex.ext_iff]
  have det (x : E4) : (euc x).det = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
    rw [EuclideanSpace.norm_sq_eq, Matrix.det_fin_two]
    simp [euc, tm, pauli, Fin.sum_univ_four, Matrix.sum_apply, Complex.ext_iff, pow_two]
    constructor <;> ring
  have key (x : E4) : euc (co (A.1 * euc x * B.1ᵀ)) = A.1 * euc x * B.1ᵀ := by
    obtain ⟨a1, a2⟩ := shape A hA
    obtain ⟨b1, b2⟩ := shape B hB
    refine euc_co _ ?_ ?_
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, map_add, map_mul, e11 x, e10 x, a1, a2, b1, b2,
        map_neg, conj_conj]
      ring
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, map_add, map_mul, e11 x, e10 x, a1, a2, b1, b2,
        map_neg, conj_conj]
      ring
  have eadd (x y : E4) : euc (x + y) = euc x + euc y := by
    simp only [euc, PiLp.add_apply, ofReal_add, add_smul, Finset.sum_add_distrib]
  have esmul (c : ℝ) (x : E4) : euc (c • x) = (c : ℂ) • euc x := by
    simp only [euc, PiLp.smul_apply, smul_eq_mul, ofReal_mul, MulAction.mul_smul, Finset.smul_sum]
  let R : E4 →ₗ[ℝ] E4 :=
    { toFun := fun x => co (A.1 * euc x * B.1ᵀ)
      map_add' := fun x y => euc_inj (by beta_reduce; rw [eadd (co _), key, key, key, eadd, mul_add, add_mul])
      map_smul' := fun c x => euc_inj (by
        beta_reduce; rw [RingHom.id_apply, esmul c (co _), key, key, esmul, _root_.Matrix.mul_smul, _root_.Matrix.smul_mul, coe_smul]) }
  have nR (x : E4) : ‖R x‖ = ‖x‖ := by
    have : ((‖R x‖ ^ 2 : ℝ) : ℂ) = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
      rw [← det, ← det]
      change (euc (co (A.1 * euc x * B.1ᵀ))).det = _
      rw [key, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, A.2, B.2, one_mul, mul_one]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by exact_mod_cast this)
  exact ⟨LinearIsometry.toLinearIsometryEquiv ⟨R, nR⟩ rfl, fun x => key x⟩

/-- **Covariance from the kernel.** -/
theorem rotate (A B : SL2) (hA : A.1 ∈ unitary M2) (hB : B.1 ∈ unitary M2) (l l' : Word T.L)
    (hl : List.Forall₂ (fun p q => q.1 = T.rot (A, B) p.1 ∧
      ∀ x x', euc x' = A.1 * euc x * B.1ᵀ → q.2 x' = p.2 x) l l') (hs : SepA (tests l)) : ω l' = ω l := by
  obtain ⟨R, hR⟩ := exists_rotation A B hA hB
  obtain ⟨w', rfl, hw⟩ := forall₂_fn l.get l' (by rwa [List.ofFn_get])
  have s := (sepA_tests l.get).1 (by rwa [List.ofFn_get])
  have e (j) (x : E4) : (w' j).2 (R x) = (l.get j).2 x := (hw j).2 x (R x) (hR x)
  have e' (j) : ((w' j).2 : E4 → ℂ) = (l.get j).2 ∘ R.symm := funext fun x => by
    have := e j (R.symm x); rwa [R.apply_symm_apply] at this
  have t (j) : tsupport ((w' j).2 : E4 → ℂ) ⊆ R.symm ⁻¹' tsupport ((l.get j).2 : E4 → ℂ) := by
    rw [e']; exact FieldNodes.tsupport_preimage _ R.symm.continuous
  have s' : Sp fun j => (w' j).2 := by
    refine ⟨fun j => ?_, fun a b n => ?_⟩
    · refine ((s.1 j).isCompact.image R.continuous).of_isClosed_subset (isClosed_tsupport _) fun x hx => ⟨_, t j hx, ?_⟩
      exact R.apply_symm_apply x
    · exact Set.disjoint_left.2 fun x ha hb => Set.disjoint_left.1 (s.2 a b n) (t a ha) (t b hb)
  have mp : MeasurePreserving (fun (x : Fin l.length → E4) j => R (x j)) volume volume :=
    volume_preserving_pi fun _ => R.measurePreserving
  let E : (Fin l.length → E4) ≃ᵐ (Fin l.length → E4) := MeasurableEquiv.piCongrRight fun _ => R.toHomeomorph.toMeasurableEquiv
  have mp' : MeasurePreserving E volume volume := mp
  rw [← congrArg ω (List.ofFn_get l), r _ _ s, r _ _ s', ← mp'.integral_comp']
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change K _ (fun j => R (x j)) (fun j => (w' j).1) * ∏ j, (w' j).2 (R (x j)) = _
  have p : ∏ j, (w' j).2 (R (x j)) = ∏ j, (l.get j).2 (x j) := Finset.prod_congr rfl fun j _ => e j (x j)
  have q : (fun j => (w' j).1) = fun j => T.rot (A, B) (l.get j).1 := funext fun j => (hw j).1
  rw [p, q]
  by_cases hx : Injective x
  · congr 1; exact h.rot _ A B hA hB x _ hx (fun j => hR (x j)) _
  · beta_reduce; rw [prod_noninj s hx, mul_zero, mul_zero]

/-! ## A label that vanishes in all words is zero -/

omit h r in
theorem par_par (V : T.L) : T.par (T.par V) = V := by
  rw [Theory.par, ← Module.End.mul_apply, ← map_mul]
  have : ((-1, -1) : SL2 × SL2) * (-1, -1) = 1 := by ext <;> simp
  rw [this]; simp

/-- Even or odd. -/
def Homg (T : Theory) (V : T.L) : Prop := T.par V = V ∨ T.par V = -V

omit h r in
/-- A multilinear function that vanishes on homogeneous labels is zero. -/
theorem homg_ind {k : ℕ} (M : MultilinearMap ℂ (fun _ : Fin k => T.L) ℂ) (z : ∀ V, (∀ a, Homg T (V a)) → M V = 0) (V) :
    M V = 0 := by
  suffices ∀ (s : Finset (Fin k)) (V : Fin k → T.L), (∀ a ∉ s, Homg T (V a)) → M V = 0 from
    this Finset.univ V fun a ha => absurd (Finset.mem_univ a) ha
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun V hom => z V fun a => hom a (Finset.not_mem_empty a)
  | insert a s _ ih =>
    intro V hom
    have part (W : T.L) (hW : Homg T W) : M (update V a W) = 0 := ih _ fun b hb => by
      by_cases e : b = a
      · subst e; rw [update_self]; exact hW
      · rw [update_of_ne e]; exact hom b fun m => (Finset.mem_insert.mp m).elim e hb
    have split : V = update V a ((1 / 2 : ℂ) • (V a + T.par (V a)) + (1 / 2 : ℂ) • (V a - T.par (V a))) := by
      rw [← smul_add, add_add_sub_cancel, ← two_smul ℂ, smul_smul]
      norm_num
    rw [split, M.map_update_add, part, part, add_zero]
    · right; rw [map_smul, map_sub, par_par, ← smul_neg, neg_sub]
    · left; rw [map_smul, map_add, par_par, add_comm]

omit r in
/-- Parity does not change the correlation functions. -/
theorem par_inv {k : ℕ} (x : Fin k → E4) (hx : Injective x) (V : Fin k → T.L) : K k x (fun j => T.par (V j)) = K k x V :=
  h.rot k (-1) (-1) neg_one_unitary neg_one_unitary x x hx (fun j => by simp) V

omit r in
/-- If `V` vanishes in the first place, it vanishes in every place. -/
theorem front (V : T.L) (z : ∀ k (V' : Fin k → T.L) (x : Fin (k + 1) → E4), Injective x → K (k + 1) x (Fin.cons V V') = 0)
    (k) (i : Fin k) (V' : Fin k → T.L) (x) (hx : Injective x) : K k x (update V' i V) = 0 := by
  -- the parity image of `V` also vanishes in the first place
  have zp : ∀ k (V' : Fin k → T.L) (x : Fin (k + 1) → E4), Injective x → K (k + 1) x (Fin.cons (T.par V) V') = 0 := by
    intro k V' x hx
    rw [← z k (fun j => T.par (V' j)) x hx, ← par_inv h x hx (Fin.cons V fun j => T.par (V' j))]
    congr 1; funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp
    · simp [par_par]
  -- homogeneous labels move to the first place
  have move (W : T.L) (hW : Homg T W)
      (z : ∀ k (V' : Fin k → T.L) (x : Fin (k + 1) → E4), Injective x → K (k + 1) x (Fin.cons W V') = 0) :
      ∀ (n k : ℕ) (i : Fin k), i.val = n → ∀ (V : Fin k → T.L) (x : Fin k → E4), Injective x → (∀ a, Homg T (V a)) →
        V i = W → K k x V = 0 := by
    intro n
    induction n with
    | zero =>
      intro k i hi V x hx _ e
      obtain _ | k := k
      · exact i.elim0
      have i0 : i = 0 := Fin.ext hi
      subst i0
      rw [← Fin.cons_self_tail V, e]
      exact z k _ x hx
    | succ n ih =>
      intro k i hi V x hx hom e
      let j : Fin k := ⟨n, by omega⟩
      have ij : j.val + 1 = i.val := hi.symm
      have c := ih k j rfl (V ∘ Equiv.swap j i) (x ∘ Equiv.swap j i) (hx.comp (Equiv.swap j i).injective)
        (fun a => hom _) (by simp [e])
      rcases hom j with a | a
      · rw [← h.even k j i ij V x hx a]; exact c
      · rcases hW with b | b
        · have := h.even k j i ij (V ∘ Equiv.swap j i) (x ∘ Equiv.swap j i) (hx.comp (Equiv.swap j i).injective)
            (by simp [e, b])
          rw [← this] at c
          have ii {α : Type} (u : Fin k → α) : (u ∘ Equiv.swap j i) ∘ Equiv.swap j i = u := by
            funext a; exact congrArg u (Equiv.swap_apply_self j i a)
          rwa [ii, ii] at c
        · rw [← neg_eq_zero, ← h.odd k j i ij V x hx a (by rw [e, b])]; exact c
  have half (W : T.L) (hW : Homg T W)
      (z : ∀ k (V' : Fin k → T.L) (x : Fin (k + 1) → E4), Injective x → K (k + 1) x (Fin.cons W V') = 0) :
      K k x (update V' i W) = 0 := by
    -- others homogeneous: use `homg_ind` for the map with the entry `i` replaced by a multiple of `W`
    have H : ∀ (s : Finset (Fin k)), i ∉ s → ∀ V : Fin k → T.L, V i = W → (∀ a ∉ s, Homg T (V a)) → K k x V = 0 := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact fun _ V e hom => move W hW z i.val k i rfl V x hx (fun a => hom a (Finset.not_mem_empty a)) e
      | insert a s _ ih =>
        intro hi V e hom
        have ia : i ≠ a := fun q => hi (q ▸ Finset.mem_insert_self _ _)
        have is : i ∉ s := fun q => hi (Finset.mem_insert_of_mem q)
        have part (U : T.L) (hU : Homg T U) : K k x (update V a U) = 0 :=
          ih is _ (by rw [update_of_ne ia]; exact e) fun b hb => by
            by_cases q : b = a
            · subst q; rw [update_self]; exact hU
            · rw [update_of_ne q]; exact hom b fun m => (Finset.mem_insert.mp m).elim q hb
        have split : V = update V a ((1 / 2 : ℂ) • (V a + T.par (V a)) + (1 / 2 : ℂ) • (V a - T.par (V a))) := by
          rw [← smul_add, add_add_sub_cancel, ← two_smul ℂ, smul_smul]
          norm_num
        rw [split, (K k x).map_update_add, part, part, add_zero]
        · right; rw [map_smul, map_sub, par_par, ← smul_neg, neg_sub]
        · left; rw [map_smul, map_add, par_par, add_comm]
    refine H (Finset.univ.erase i) (Finset.not_mem_erase _ _) _ (update_self _ _ _) fun a ha => ?_
    have : a = i := not_not.1 fun q => ha (Finset.mem_erase.2 ⟨q, Finset.mem_univ a⟩)
    subst this; rw [update_self]; exact hW
  have split : V = (1 / 2 : ℂ) • (V + T.par V) + (1 / 2 : ℂ) • (V - T.par V) := by
    rw [← smul_add, add_add_sub_cancel, ← two_smul ℂ, smul_smul]
    norm_num
  have cs (k) (V' : Fin k → T.L) (x : Fin (k + 1) → E4) (W : T.L) :
      K (k + 1) x (Fin.cons W V') = (K (k + 1) x) (update (Fin.cons 0 V') 0 W) := by rw [Fin.update_cons_zero]
  rw [split, (K k x).map_update_add, half, half, add_zero]
  · right; rw [map_smul, map_sub, par_par, ← smul_neg, neg_sub]
  · intro k V' x hx
    rw [cs, MultilinearMap.map_update_smul, MultilinearMap.map_update_sub, ← cs, ← cs, z k V' x hx, zp k V' x hx]; simp
  · left; rw [map_smul, map_add, par_par, add_comm]
  · intro k V' x hx
    rw [cs, MultilinearMap.map_update_smul, MultilinearMap.map_update_add, ← cs, ← cs, z k V' x hx, zp k V' x hx]; simp

/-- Nonzero at a point gives nonzero for test functions close to this point. -/
theorem smear {k : ℕ} (V : Fin k → T.L) (x₀ : Fin k → E4) (hx : Injective x₀) (ne : K k x₀ V ≠ 0) :
    ∃ f : Fin k → Test, Sp f ∧ ω (List.ofFn fun j => (V j, f j)) ≠ 0 := by
  have ca : ContinuousAt (fun x => K k x V) x₀ :=
    (h.smooth k V).continuousOn.continuousAt ((injective_open k).mem_nhds hx)
  have ev : ∀ᶠ x in 𝓝 x₀, Injective x ∧ ‖K k x V - K k x₀ V‖ < ‖K k x₀ V‖ / 2 :=
    (show ∀ᶠ x in 𝓝 x₀, Injective x from (injective_open k).mem_nhds hx).and
      (((ca.sub continuousAt_const).norm.eventually_lt continuousAt_const (by simpa using ne)))
  obtain ⟨ε, hε, ball⟩ := Metric.eventually_nhds_iff.1 ev
  -- the distance of two points
  have cl : ∀ x : Fin k → E4, (∀ j, dist (x j) (x₀ j) ≤ ε / 2) → Injective x ∧ ‖K k x V - K k x₀ V‖ < ‖K k x₀ V‖ / 2 :=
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
    refine ⟨cs, fun i j n => Set.disjoint_left.2 fun y hi hj => ?_⟩
    have := (cl (update (update x₀ i y) j y) fun a => ?_).1
    · refine n (this ?_); rw [update_of_ne n, update_self, update_self]
    · by_cases q : a = j
      · subst q; rw [update_self]; exact fs a hj
      · rw [update_of_ne q]
        by_cases q' : a = i
        · subst q'; rw [update_self]; exact fs a hi
        · rw [update_of_ne q', dist_self]; positivity
  refine ⟨f, sf, fun z => ?_⟩
  rw [r k (fun j => (V j, f j)) sf] at z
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
  have d : K k x₀ V = -∫ x : Fin k → E4, (K k x V - K k x₀ V) * ∏ j, f j (x j) := by
    simp only [sub_mul]
    rw [integral_sub (dens_integrable h V sf) (pi'.const_mul _), z, integral_const_mul]
    have io : ∫ x, (p x : ℂ) = ((∫ x, p x : ℝ) : ℂ) := integral_ofReal
    simp only [pe]
    rw [io, p1]; simp
  have bd : ‖K k x₀ V‖ ≤ ‖K k x₀ V‖ / 2 := by
    conv_lhs => rw [d, norm_neg]
    calc _ ≤ ∫ x, ‖K k x₀ V‖ / 2 * p x := by
          refine norm_integral_le_of_norm_le (ip.const_mul _) (Eventually.of_forall fun x => ?_)
          rw [norm_mul, pe, norm_real, Real.norm_of_nonneg (p0 x)]
          by_cases m : x ∈ box f
          · exact mul_le_mul_of_nonneg_right (cl x fun j => fs j (m j trivial)).2.le (p0 x)
          · have : p x = 0 := by have := pe x; rw [prod_out m] at this; exact_mod_cast this.symm
            rw [this]; simp
      _ = _ := by rw [integral_const_mul, p1, mul_one]
  have : 0 < ‖K k x₀ V‖ := norm_pos_iff.2 ne
  linarith

/-- **Separation from the kernel.** -/
theorem separating (V : T.L) (ne : V ≠ 0) : ∃ (g : Test) (l : Word T.L), SepA (tests ((V, g) :: l)) ∧
    ω ((V, g) :: l) ≠ 0 := by
  obtain ⟨k, V', x, hx, nz⟩ : ∃ k, ∃ (V' : Fin k → T.L) (x : Fin (k + 1) → E4), Injective x ∧
      K (k + 1) x (Fin.cons V V') ≠ 0 := by
    by_contra q
    push_neg at q
    obtain ⟨k, i, V', x, hx, nz⟩ := h.sep V ne
    exact nz (front h V q k i V' x hx)
  obtain ⟨f, sf, nf⟩ := smear h r _ x hx nz
  have e : List.ofFn (fun j => ((Fin.cons V V' : Fin (k + 1) → T.L) j, f j)) =
      (V, f 0) :: List.ofFn fun j => (V' j, f j.succ) := by simp [List.ofFn_succ]
  rw [e] at nf
  refine ⟨f 0, _, ?_, nf⟩
  rw [← e, sepA_tests]; exact sf

end kernel

end LatticeDag.Xi
