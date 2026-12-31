import TargetReconstruction.Bare.Nodes

namespace TargetReconstruction
open Matrix Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap ComplexConjugate
noncomputable section

namespace BareTurned

abbrev Mat := Matrix (Fin 4) (Fin 4) ℤ
abbrev Spin := Matrix (Fin 4) (Fin 4) ℂ

def Columns (M : Mat) : Prop :=
  ∀ i, ∃ l, (M l i = 1 ∨ M l i = -1) ∧ ∀ k, k ≠ l → M k i = 0

lemma columns (h2 : AngleEntries) {A B : SL2} {M : Mat} (h : RightAngle A B)
    (hm : Turns A B (M.map Int.cast)) : Columns M := by
  obtain ⟨σ, s, hs, e⟩ := (h2 A B M h hm).2.2
  intro i
  refine ⟨σ i, ?_, fun k hk => by simp [e, hk]⟩
  simpa [e] using hs i

lemma exists_pull {M : Mat} (h : Columns M) (U : Links) : ∃ V, PulledBack M U V := by
  choose σ hs hz using h
  refine ⟨fun e => if M (σ e.2) e.2 = 1 then U (aboutOne M e.1, σ e.2)
    else (U (aboutOne M (e.1 + Pi.single e.2 1), σ e.2))⁻¹, ?_⟩
  intro y i l
  by_cases hl : l = σ i
  · subst l
    rcases hs i with hi | hi <;> simp [hi]
  · simp [hz i l hl]

def pull {M : Mat} (h : Columns M) (U : Links) : Links := (exists_pull h U).choose

lemma pulled {M : Mat} (h : Columns M) (U : Links) : PulledBack M U (pull h U) :=
  (exists_pull h U).choose_spec

lemma unique {M : Mat} (h : Columns M) {U V : Links} (e : PulledBack M U V) :
    pull h U = V := by
  funext ⟨y,i⟩
  obtain ⟨l, hl, _⟩ := h i
  rcases hl with hl | hl
  · exact ((pulled h U y i l).1 hl).trans ((e y i l).1 hl).symm
  · exact ((pulled h U y i l).2 hl).trans ((e y i l).2 hl).symm

lemma about_mul (M N : Mat) (y : Point) :
    aboutOne M (aboutOne N y) = aboutOne (M * N) y := by
  funext k
  simp [aboutOne, mulVec_mulVec]

lemma about_step (N : Mat) (y : Point) (i : Fin 4) :
    aboutOne N (y + Pi.single i 1) = aboutOne N y + N.col i := by
  have e : (fun k => y k + (Pi.single i 1 : Point) k - 1) =
      (fun k => y k - 1) + Pi.single i 1 := by
    funext k
    simp only [Pi.add_apply]
    abel
  funext k
  simp only [aboutOne, e, mulVec_add, mulVec_single_one, Pi.add_apply, add_assoc]

lemma pull_mul {M N : Mat} (h : Columns M) (k : Columns N) (hk : Columns (M * N))
    (U : Links) : pull k (pull h U) = pull hk U := by
  funext ⟨y,i⟩
  obtain ⟨j, hj, hz⟩ := k i
  obtain ⟨l, hl, _⟩ := h j
  have prod : (M * N) l i = M l j * N j i := by
    rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · intro a _ ha
      rw [hz a ha, mul_zero]
    · simp
  have col : N.col i = Pi.single j (N j i) := by
    funext a
    by_cases ha : a = j <;> simp [ha, hz]
  rcases hj with hj | hj
  · rw [(pulled k _ y i j).1 hj]
    rcases hl with hl | hl
    · rw [(pulled h _ _ j l).1 hl, about_mul, (pulled hk _ y i l).1 (by simp [prod, hl, hj])]
    · rw [(pulled h _ _ j l).2 hl, (pulled hk _ y i l).2 (by simp [prod, hl, hj]),
          ← about_mul, about_step N, col, hj]
  · rw [(pulled k _ y i j).2 hj]
    rcases hl with hl | hl
    · rw [(pulled h _ _ j l).1 hl, about_mul, (pulled hk _ y i l).2 (by simp [prod, hl, hj])]
    · have cancel : aboutOne N (y + Pi.single i 1) + Pi.single j 1 = aboutOne N y := by
        rw [about_step, col, hj, Pi.single_neg, add_assoc, neg_add_cancel, add_zero]
      rw [(pulled h _ _ j l).2 hl, cancel, inv_inv, about_mul,
        (pulled hk _ y i l).1 (by simp [prod, hl, hj])]

lemma spin_mul (A B A' B' : SL2) :
    liftSpin (A * A') (B * B') = liftSpin A' B' * liftSpin A B := by
  let r := reindexAlgEquiv ℂ ℂ (finSumFinEquiv (m := 2) (n := 2))
  change r (fromBlocks ((A * A')⁻¹).val 0 0 (B * B').valᵀ) =
    r (fromBlocks (A'⁻¹).val 0 0 B'.valᵀ) * r (fromBlocks (A⁻¹).val 0 0 B.valᵀ)
  rw [← map_mul, fromBlocks_multiply, _root_.mul_inv_rev]
  simp only [Matrix.SpecialLinearGroup.coe_mul, transpose_mul, zero_mul, mul_zero,
    add_zero, zero_add]

lemma spin_one : liftSpin 1 1 = 1 := by
  let r := reindexAlgEquiv ℂ ℂ (finSumFinEquiv (m := 2) (n := 2))
  change r (fromBlocks ((1 : SL2)⁻¹).val 0 0 (1 : SL2).valᵀ) = 1
  rw [inv_one]
  change r (fromBlocks 1 0 0 (1 : Matrix (Fin 2) (Fin 2) ℂ)ᵀ) = 1
  rw [transpose_one, fromBlocks_one, map_one]

lemma gluino (M : Mat) (s : Spin) (q : Point × Fin 4 × Fin 3) :
    turnGluinos M s (bareGluino q) =
      ∑ β, s q.2.1 β • bareGluino (M *ᵥ q.1, β, q.2.2) := by
  simp only [bareGluino, turnGluinos, ExteriorAlgebra.map_apply_ι,
    Finsupp.linearCombination_single, one_smul, map_sum, map_smul]

lemma gluinos_mul (M N : Mat) (s t : Spin) :
    (turnGluinos M s).comp (turnGluinos N t) = turnGluinos (M * N) (t * s) := by
  apply ExteriorAlgebra.hom_ext
  apply Finsupp.basisSingleOne.ext
  intro q
  change turnGluinos M s (turnGluinos N t (bareGluino q)) =
    turnGluinos (M * N) (t * s) (bareGluino q)
  simp only [gluino, map_sum, map_smul, Finset.smul_sum, smul_smul, mulVec_mulVec,
    Matrix.mul_apply, Finset.sum_smul]
  rw [Finset.sum_comm]

lemma gluinos_one : turnGluinos 1 1 = AlgHom.id ℂ Gluinos := by
  apply ExteriorAlgebra.hom_ext
  apply Finsupp.basisSingleOne.ext
  intro q
  change turnGluinos 1 1 (bareGluino q) = bareGluino q
  simp [gluino, Matrix.one_apply]

lemma inv_link (g : SU2) : (g⁻¹).val = g.val.adjugate := by
  apply left_inv_eq_right_inv (a := g.val)
  · exact congrArg Subtype.val (inv_mul_cancel g)
  · rw [Matrix.mul_adjugate, (mem_specialUnitaryGroup_iff.mp g.property).2, one_smul]

def entry (e : Point × Fin 4) (a b : Fin 2) (U : Links) : Gluinos :=
  algebraMap ℂ Gluinos ((U e).val a b)

lemma entry_mem (e : Point × Fin 4) (a b : Fin 2) : entry e a b ∈ Bare :=
  Algebra.subset_adjoin (Or.inl ⟨(e,a,b),rfl⟩ : entry e a b ∈ letters)

lemma inv_entry_mem (e : Point × Fin 4) (a b : Fin 2) :
    (fun U : Links => algebraMap ℂ Gluinos (((U e)⁻¹).val a b)) ∈ Bare := by
  simp only [inv_link, Matrix.adjugate_fin_two]
  fin_cases a <;> fin_cases b
  · exact entry_mem e 1 1
  · change (fun U : Links => algebraMap ℂ Gluinos (-(U e).val 0 1)) ∈ Bare
    simp only [map_neg]
    exact Bare.neg_mem (entry_mem e 0 1)
  · change (fun U : Links => algebraMap ℂ Gluinos (-(U e).val 1 0)) ∈ Bare
    simp only [map_neg]
    exact Bare.neg_mem (entry_mem e 1 0)
  · exact entry_mem e 0 0

end BareTurned

private lemma countable_products {X : Type} [Monoid X] {s : Set X} (hs : s.Countable) :
    (Submonoid.closure s : Set X).Countable := by
  letI : Countable s := hs.to_subtype
  apply (Set.countable_range (fun l : List s => (l.map Subtype.val).prod)).mono
  intro x hx
  induction hx using Submonoid.closure_induction with
  | mem x h => exact ⟨[⟨x,h⟩], by simp⟩
  | one => exact ⟨[], rfl⟩
  | mul x y _ _ hx hy =>
    obtain ⟨l, rfl⟩ := hx
    obtain ⟨r, rfl⟩ := hy
    exact ⟨l ++ r, by simp⟩

theorem bareCountable : BareCountable := by
  have hc : letters.Countable := (Set.countable_range _).union (Set.countable_range _)
  let S : Set (Links → Gluinos) := Submonoid.closure letters
  have hs : S.Countable := countable_products hc
  have span : Bare.toSubmodule = Submodule.span ℂ S := Algebra.adjoin_eq_span ℂ letters
  let f := Bare.toSubmodule.subtype
  have inj : Function.Injective f := Submodule.subtype_injective _
  obtain ⟨b, hb⟩ := (hs.preimage inj).exists_eq_range ⟨⟨1, Bare.one_mem⟩, (Submonoid.closure letters).one_mem⟩
  refine ⟨b, Submodule.map_injective_of_injective inj ?_⟩
  have im : f '' (f ⁻¹' S) = S := by
    refine Set.image_preimage_eq_of_subset ?_
    intro x hx
    have h : x ∈ Bare.toSubmodule := by rw [span]; exact Submodule.subset_span hx
    exact ⟨⟨x,h⟩,rfl⟩
  rw [Submodule.map_span, ← hb, im, Submodule.map_subtype_top, span]

namespace BareTurned

def rotate {M : Mat} (h : Columns M) (s : Spin) :
    (Links → Gluinos) →ₐ[ℂ] (Links → Gluinos) :=
  AlgHom.pi fun U : Links =>
    (turnGluinos M s).comp (Pi.evalAlgHom ℂ (fun _ : Links => Gluinos) (pull h U))

lemma rotate_entry {M : Mat} (h : Columns M) (s : Spin) (y : Point) (i : Fin 4)
    (a b : Fin 2) : rotate h s (entry (y,i) a b) ∈ Bare := by
  have e : rotate h s (entry (y,i) a b) =
      fun U => algebraMap ℂ Gluinos ((pull h U (y,i)).val a b) := by
    funext U
    exact (turnGluinos M s).commutes _
  obtain ⟨l, hl, _⟩ := h i
  rw [e]
  rcases hl with hl | hl
  · simp only [fun U => (pulled h U y i l).1 hl]
    exact entry_mem _ a b
  · simp only [fun U => (pulled h U y i l).2 hl]
    exact inv_entry_mem _ a b

lemma rotate_gluino {M : Mat} (h : Columns M) (s : Spin) (q : Point × Fin 4 × Fin 3) :
    rotate h s (fun _ => bareGluino q) ∈ Bare := by
  have e : rotate h s (fun _ => bareGluino q) =
      ∑ β, s q.2.1 β • (fun _ : Links => bareGluino (M *ᵥ q.1, β, q.2.2)) := by
    funext U
    rw [Finset.sum_apply]
    exact gluino M s q
  rw [e]
  apply Bare.sum_mem
  intro β _
  apply Bare.smul_mem
  apply Algebra.subset_adjoin
  exact Or.inr ⟨(M *ᵥ q.1, β, q.2.2), rfl⟩

lemma stable {M : Mat} (h : Columns M) (s : Spin) :
    Bare ≤ Bare.comap (rotate h s) := by
  apply Algebra.adjoin_le
  rintro _ (⟨⟨⟨y,i⟩,a,b⟩, rfl⟩ | ⟨q,rfl⟩)
  · exact rotate_entry h s y i a b
  · exact rotate_gluino h s q

def action {M : Mat} (h : Columns M) (s : Spin) : Bare →ₗ[ℂ] Bare :=
  ((rotate h s).comp Bare.val).codRestrict Bare (fun v => stable h s v.property) |>.toLinearMap

lemma exists_action (h1 : AngleMatrix) (h2 : AngleEntries) (A B : SL2) :
    ∃ t : Bare →ₗ[ℂ] Bare, RightAngle A B → ∀ (M : Mat), Turns A B (M.map Int.cast) →
      ∀ (h : Columns M) (v : Bare) (U : Links),
        (t v).val U = turnGluinos M (liftSpin A B) (v.val (pull h U)) := by
  by_cases hr : RightAngle A B
  · obtain ⟨M, hm, uniq⟩ := h1 A B hr
    refine ⟨action (columns h2 hr hm) (liftSpin A B), ?_⟩
    intro _ N hn h v U
    obtain rfl := uniq N hn
    rfl
  · exact ⟨0, fun ha => (hr ha).elim⟩

lemma pull_one (h : Columns 1) (U : Links) : pull h U = U := by
  funext ⟨y,i⟩
  have e : aboutOne 1 y = y := by funext k; simp [aboutOne]
  rw [(pulled h U y i i).1 (by simp), e]

end BareTurned

open BareTurned in
theorem bareTurnMap_of (h1 : AngleMatrix) (h2 : AngleEntries) (h3 : AngleGroup) : BareTurnMap := by
  choose t ht using exists_action h1 h2
  refine ⟨t, ?_, ?_, ?_⟩
  · intro A B hr v v'
    constructor
    · intro e
      obtain ⟨M, hm, _⟩ := h1 A B hr
      apply Subtype.ext
      funext U
      rw [ht A B hr M hm (columns h2 hr hm)]
      exact e M hm U _ (pulled _ U)
    · rintro rfl M hm U V h
      rw [ht A B hr M hm (columns h2 hr hm), BareTurned.unique _ h]
  · have hr : RightAngle 1 1 := by
      have e : (1 : SL2).val ∈ unitaryGroup (Fin 2) ℂ := by simp
      exact ⟨e, e, 1, fun y => by simp, fun μ ν => by by_cases h : μ = ν <;> simp [Matrix.one_apply, h]⟩
    have hm : Turns 1 1 ((1 : Mat).map Int.cast) := by
      have e : (1 : Mat).map (Int.cast : ℤ → ℝ) = 1 := by
        ext i j
        simp [Matrix.one_apply]
      rw [e]
      intro y
      simp
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    funext U
    rw [ht 1 1 hr 1 hm (columns h2 hr hm), pull_one, BareTurned.spin_one, gluinos_one]
    rfl
  · intro A B A' B' hr hr'
    obtain ⟨M, hm, _⟩ := h1 A B hr
    obtain ⟨N, hn, _⟩ := h1 A' B' hr'
    have hrp := h3.1 A B A' B' hr hr'
    have hp := h3.2.2.1 A B A' B' M N hm hn
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    funext U
    rw [LinearMap.comp_apply, ht _ _ hrp _ hp (columns h2 hrp hp),
      ht _ _ hr _ hm (columns h2 hr hm), ht _ _ hr' _ hn (columns h2 hr' hn),
      pull_mul _ _ (columns h2 hrp hp), BareTurned.spin_mul, ← gluinos_mul]
    rfl

end
end TargetReconstruction
