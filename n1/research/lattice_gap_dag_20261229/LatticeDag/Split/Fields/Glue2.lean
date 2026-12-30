import LatticeDag.Split.Fields.Glue1
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# From local kernels to one smooth function of all configurations of different points

The local kernels agree where two of them are defined, because they have the same integrals. A partition of unity then gives the words of all tests with
compact, separated supports.
-/

noncomputable section
namespace LatticeDag.Split
open Filter Topology Function MeasureTheory Complex GoT LatticeGap LatticeGap.Xi Xi Compact BoundsSplit FieldNodes LatticeDag.Symmetry
open scoped ContDiff

variable {Λ : Fam}

theorem near_box {k : ℕ} {x₀ : Fin k → E4} {r : ℝ} (hr : 0 < r) {f : Fin k → Test} (hf : ∀ j, tsupport (f j) ⊆ Metric.ball (x₀ j) r) : box f ⊆ Metric.ball x₀ r :=
  fun x hx => by rw [ball_pi _ hr]; exact fun j _ => hf j (hx j trivial)

/-- Two local kernels agree where both are defined. -/
theorem local_unique {k : ℕ} {x₀ x₁ x : Fin k → E4} {r₀ r₁ : ℝ} {g₀ g₁ : Kern k} (h₀ : LocalKer Λ x₀ r₀ g₀) (h₁ : LocalKer Λ x₁ r₁ g₁)
    (hx₀ : x ∈ Metric.ball x₀ r₀) (hx₁ : x ∈ Metric.ball x₁ r₁) : g₀ x = g₁ x := by
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 (Metric.isOpen_ball.inter Metric.isOpen_ball) x ⟨hx₀, hx₁⟩
  have b0 : Metric.ball x r ⊆ Metric.ball x₀ r₀ := fun y hy => (hb hy).1
  have b1 : Metric.ball x r ⊆ Metric.ball x₁ r₁ := fun y hy => (hb hy).2
  have inj : ∀ y ∈ Metric.ball x r, Injective y := fun y hy => h₀.2.1 y (b0 hy)
  have c0 := fun V => ((h₀.2.2.1 V).mono b0).continuousOn
  have c1 := fun V => ((h₁.2.2.1 V).mono b1).continuousOn
  have comp : ∀ {x₂ : Fin k → E4} {r₂ : ℝ}, Metric.ball x r ⊆ Metric.ball x₂ r₂ → 0 < r₂ → ∀ j, Metric.ball (x j) r ⊆ Metric.ball (x₂ j) r₂ := fun {x₂ r₂} hs h2 j z hz => by
    have m : update x j z ∈ Metric.ball x r := by
      rw [ball_pi _ hr]; intro i _
      by_cases e : i = j
      · subst e; rwa [update_self]
      · rw [update_of_ne e]; exact Metric.mem_ball_self hr
    have := hs m
    rw [ball_pi _ h2] at this
    simpa using this j trivial
  refine MultilinearMap.ext fun V => sub_eq_zero.1 ?_
  refine zero_local (g := fun y => g₀ y V - g₁ y V) (inj x (Metric.mem_ball_self hr)) hr ((c0 V).sub (c1 V)) fun f sf hf => ?_
  have bO := near_box hr hf
  simp only [sub_mul]
  rw [integral_sub (dens_int' (c0 V) sf bO) (dens_int' (c1 V) sf bO), sub_eq_zero]
  exact const_eq (h₀.2.2.2 V f fun j => (hf j).trans (comp b0 h₀.1 j)) (h₁.2.2.2 V f fun j => (hf j).trans (comp b1 h₁.1 j))

/-- A smooth cut of a test. -/
theorem exists_cut (f : Test) (hf : HasCompactSupport f) {χ : E4 → ℝ} (hχ : ContDiff ℝ ∞ χ) : ∃ g : Test, ∀ x, g x = χ x * f x := by
  have s : ContDiff ℝ ∞ fun x => (χ x : ℂ) * f x := (Complex.ofRealCLM.contDiff.comp hχ).mul f.smooth'
  have c : HasCompactSupport fun x => (χ x : ℂ) * f x := hf.mul_left
  exact ⟨c.toSchwartzMap s, fun x => rfl⟩

/-- A compactly supported test is a finite sum of pieces with small supports. -/
theorem exists_pieces {k : ℕ} {f : Fin k → Test} (hf : ∀ j, HasCompactSupport (f j)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (t : Finset E4) (g : Fin k → t → Test), (∀ j, f j = ∑ c, g j c) ∧ ∀ j c, tsupport (g j c) ⊆ tsupport (f j) ∩ Metric.ball c.1 δ := by
  classical
  have cK : IsCompact (⋃ j, tsupport (f j)) := isCompact_iUnion fun j => hf j
  obtain ⟨t, -, ht⟩ := cK.elim_nhds_subcover (fun x => Metric.ball x δ) fun x _ => Metric.ball_mem_nhds x hδ
  obtain ⟨χ, hχ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (modelWithCornersSelf ℝ E4) cK.isClosed (fun c : t => Metric.ball c.1 δ)
    (fun _ => Metric.isOpen_ball) (ht.trans fun x hx => by simpa using hx)
  choose g hg using fun j (c : t) => exists_cut (f j) (hf j) (χ c).contMDiff.contDiff
  refine ⟨t, g, fun j => ?_, fun j c => Set.subset_inter ?_ ?_⟩
  · ext x
    have e : (∑ c, g j c) x = ∑ c, g j c x := by
      change (∑ c, g j c).toFun x = _
      induction (Finset.univ : Finset t) using Finset.induction_on with
      | empty => rfl
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
    rw [e]; simp only [hg]
    rw [← Finset.sum_mul]
    by_cases m : x ∈ tsupport (f j)
    · have := χ.sum_eq_one (Set.mem_iUnion.2 ⟨j, m⟩)
      rw [finsum_eq_sum_of_fintype] at this
      rw [← Complex.ofReal_sum, this, Complex.ofReal_one, one_mul]
    · rw [image_eq_zero_of_nmem_tsupport m, mul_zero]
  · refine closure_mono fun x hx => ?_
    rw [mem_support, hg] at hx; exact right_ne_zero_of_mul hx
  · refine subset_trans (closure_mono fun x hx => ?_) (hχ c)
    rw [mem_support, hg] at hx; exact fun z => hx (by rw [z, ofReal_zero, zero_mul])

/-- The words at one cutoff, as a multilinear map of the tests. -/
def Multi.map (m : Multi Λ) (i N : ℕ) {k : ℕ} (V : Fin k → Label) : MultilinearMap ℂ (fun _ : Fin k => Test) ℂ where
  toFun f := Λ i N k V f
  map_update_add' f a x y := by convert m.addR i N k V f a x y
  map_update_smul' f a c x := by convert m.smulR i N k V f a c x

theorem Multi.zero (m : Multi Λ) (i N : ℕ) {k : ℕ} (V : Fin k → Label) (f : Fin k → Test) (j : Fin k) (h : f j = 0) : Λ i N k V f = 0 :=
  (m.map i N V).map_coord_zero j h

/-- **Gluing.** -/
theorem glue (m : Multi Λ) {k : ℕ} (h : ∀ x₀ : Fin k → E4, Injective x₀ → ∃ r g, LocalKer Λ x₀ r g) :
    ∃ G : Kern k, (∀ V, ContDiffOn ℝ ∞ (fun x => G x V) {x | Injective x}) ∧
      ∀ V f, Sp f → Tiny fun i N => Λ i N k V f - ∫ x : Fin k → E4, G x V * ∏ j, f j (x j) := by
  classical
  choose! r g hg using h
  let G : Kern k := fun x => g x x
  have Ge : ∀ x₀, Injective x₀ → ∀ x ∈ Metric.ball x₀ (r x₀), G x = g x₀ x := fun x₀ h₀ x hx => by
    have hi := (hg x₀ h₀).2.1 x hx
    change g x x = g x₀ x
    exact local_unique (hg x hi) (hg x₀ h₀) (Metric.mem_ball_self (hg x hi).1) hx
  have smooth : ∀ V, ContDiffOn ℝ ∞ (fun x => G x V) {x | Injective x} := fun V x hx => by
    have nb := Metric.ball_mem_nhds x (hg x hx).1
    refine (((hg x hx).2.2.1 V).contDiffAt nb |>.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [nb] with y hy
    rw [Ge x hx y hy]
  refine ⟨G, smooth, fun V f hf => ?_⟩
  -- one size for the whole support
  obtain ⟨δ, hδ, leb⟩ := lebesgue_number_lemma_of_metric (s := box f) (c := fun x₀ : {x : Fin k → E4 // Injective x} => Metric.ball x₀.1 (r x₀.1)) (box_compact hf)
    (fun _ => Metric.isOpen_ball) fun x hx => Set.mem_iUnion.2 ⟨⟨x, box_inj hf hx⟩, Metric.mem_ball_self (hg x (box_inj hf hx)).1⟩
  obtain ⟨t, u, hu, su⟩ := exists_pieces hf.1 (half_pos hδ)
  have piece : ∀ c : Fin k → t, Sp (fun j => u j (c j)) := fun c =>
    ⟨fun j => (hf.1 j).of_isClosed_subset (isClosed_tsupport _) fun x hx => (su j _ hx).1,
      fun a b n => (hf.2 a b n).mono (fun x hx => (su a _ hx).1) fun x hx => (su b _ hx).1⟩
  have dens : ∀ c : Fin k → t, Integrable fun x : Fin k → E4 => G x V * ∏ j, u j (c j) (x j) := fun c =>
    dens_int' (smooth V).continuousOn (piece c) fun x hx => box_inj (piece c) hx
  have each : ∀ c : Fin k → t, Tiny fun i N => Λ i N k V (fun j => u j (c j)) - ∫ x : Fin k → E4, G x V * ∏ j, u j (c j) (x j) := fun c => by
    by_cases z : ∃ j, u j (c j) = 0
    · obtain ⟨j, hj⟩ := z
      refine Tiny.zero.congr fun i N => ?_
      rw [m.zero i N V _ j hj]
      have : ∀ x : Fin k → E4, G x V * ∏ j, u j (c j) (x j) = 0 := fun x => by
        rw [Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hj]; rfl), mul_zero]
      simp [this]
    · push_neg at z
      have ne : ∀ j, ∃ y, y ∈ tsupport (u j (c j)) := fun j => by
        by_contra q
        exact z j (by ext y; exact image_eq_zero_of_nmem_tsupport fun h => q ⟨y, h⟩)
      choose y hy using ne
      have yb : y ∈ box f := fun j _ => (su j _ (hy j)).1
      obtain ⟨⟨x₀, h₀⟩, sub⟩ := leb y yb
      have inside : ∀ j, tsupport (u j (c j)) ⊆ Metric.ball (x₀ j) (r x₀) := fun j w hw => by
        have d : dist w (y j) < δ := by
          have a := (su j _ hw).2; have b := (su j _ (hy j)).2
          rw [Metric.mem_ball] at a b
          linarith [dist_triangle_right w (y j) (c j).1]
        have mem : update y j w ∈ Metric.ball y δ := by
          rw [ball_pi _ hδ]; intro i _
          by_cases e : i = j
          · subst e; rwa [update_self]
          · rw [update_of_ne e]; exact Metric.mem_ball_self hδ
        have := sub mem
        rw [ball_pi _ (hg x₀ h₀).1] at this
        simpa using this j trivial
      refine ((hg x₀ h₀).2.2.2 V _ inside).congr fun i N => ?_
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      beta_reduce
      by_cases hx : x ∈ box fun j => u j (c j)
      · rw [Ge x₀ h₀ x (near_box (hg x₀ h₀).1 inside hx)]
      · rw [prod_out hx, mul_zero, mul_zero]
  refine (Tiny.sum Finset.univ fun c _ => each c).congr fun i N => ?_
  rw [Finset.sum_sub_distrib]
  congr 1
  · have := (m.map i N V).map_sum (fun j => u j)
    simp only [← hu] at this
    exact this.symm
  · rw [← integral_finset_sum _ fun c _ => dens c]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    beta_reduce
    rw [← Finset.mul_sum]
    congr 1
    have e : ∀ j, f j (x j) = ∑ c, u j c (x j) := fun j => by
      conv_lhs => rw [hu j]
      change (∑ c, u j c).toFun (x j) = _
      induction (Finset.univ : Finset t) using Finset.induction_on with
      | empty => rfl
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
    simp only [e, Finset.prod_univ_sum, Fintype.piFinset_univ]

/-- Kernels at every configuration of different points, from ordered points, rotations and exchanges. -/
theorem local_all {q : Module.End ℂ Label} (ex : Exch Λ q) {k : ℕ} {K : Kern k} (hK : ∀ V, ContDiffOn ℝ ∞ (fun x => K x V) Later)
    (ord : ∀ V f, TimeOrdered f → Tiny fun i N => Λ i N k V f - ∫ x : Fin k → E4, K x V * ∏ j, f j (x j))
    (rot : ∀ A : SL2, A.1 ∈ Matrix.unitaryGroup (Fin 2) ℂ → ∀ R : E4 ≃ₗᵢ[ℝ] E4, (∀ x, euc (R x) = A.1 * euc x * (1 : SL2).1.transpose) → ∃ ρ : Module.End ℂ Label,
      ∀ (V : Fin k → Label) (f : Fin k → Test), Sp f → Tiny fun i N => Λ i N k (fun j => ρ (V j)) (fun j => turnT R (f j)) - Λ i N k V f)
    (x₀ : Fin k → E4) (hx : Injective x₀) : ∃ r g, LocalKer Λ x₀ r g := by
  classical
  let s : Finset E4 := (Finset.univ.filter fun p : Fin k × Fin k => p.1 ≠ p.2).image fun p => x₀ p.1 - x₀ p.2
  obtain ⟨A, hA, hR⟩ := exists_turn s fun d hd => by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hd
    exact sub_ne_zero.2 fun e => (Finset.mem_filter.1 hp).2 (hx e)
  obtain ⟨R, R1⟩ := exists_rotation A 1 hA (Submonoid.one_mem _)
  obtain ⟨ρ, hρ⟩ := rot A hA R R1
  refine local_turn hρ ?_
  obtain ⟨τ, hτ⟩ := sort_times (x := fun j => R (x₀ j)) fun a b n e => by
    refine hR R R1 (x₀ a - x₀ b) (Finset.mem_image.2 ⟨(a, b), by simpa using n, rfl⟩) ?_
    beta_reduce at e
    rw [map_sub, PiLp.sub_apply, e, sub_self]
  exact local_perm ex τ (local_ordered hK ord hτ)

end LatticeDag.Split
