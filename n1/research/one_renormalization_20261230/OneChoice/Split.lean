import Mathlib

/-! # One linear map for a filtered space from one map for each degree

`A 0 ≤ A 1 ≤ …` exhausts the space `L` of labels, and `B 0 ≤ B 1 ≤ …` is a filtration of `W`. For each `n` a linear map `J n : L → W` respects the
filtrations up to `n`. `glue` is one map `R = Σ_n J n ∘ P n` with fixed linear maps `P n` that depend on the filtration `A` only. If for each `n` the
images `J n (A n)` fill `B n` modulo a subspace `N`, then so do the images `R (A n)`, for all `n` at once (`glue_full`). `R` does not depend on `N`. -/

namespace OneChoice

open Finset

variable {K L W : Type*} [Field K] [AddCommGroup L] [Module K L] [AddCommGroup W] [Module K W]

/-- A linear projection onto each step of the filtration. -/
theorem exists_projection (A : ℕ → Submodule K L) : ∃ Q : ℕ → L →ₗ[K] L, (∀ n V, Q n V ∈ A n) ∧ ∀ n, ∀ V ∈ A n, Q n V = V := by
  choose p hp using fun n => (A n).subtype.exists_leftInverse_of_injective (A n).ker_subtype
  refine ⟨fun n => (A n).subtype ∘ₗ p n, fun n V => (p n V).2, fun n V hV => ?_⟩
  have := LinearMap.congr_fun (hp n) ⟨V, hV⟩
  exact congrArg Subtype.val this

/-- `A` exhausts `L`, and `Q n` is a projection onto `A n`. -/
structure Steps (A : ℕ → Submodule K L) (Q : ℕ → L →ₗ[K] L) : Prop where
  mono : Monotone A
  all : ∀ V, ∃ n, V ∈ A n
  mem : ∀ n V, Q n V ∈ A n
  id : ∀ n, ∀ V ∈ A n, Q n V = V

/-- The part of degree `n`. -/
def part (Q : ℕ → L →ₗ[K] L) : ℕ → L →ₗ[K] L
  | 0 => Q 0
  | n + 1 => Q (n + 1) - Q n

variable {A : ℕ → Submodule K L} {Q : ℕ → L →ₗ[K] L} (S : Steps A Q)
include S

theorem Steps.part_mem : ∀ n V, part Q n V ∈ A n
  | 0, V => S.mem 0 V
  | n + 1, V => (A (n + 1)).sub_mem (S.mem _ V) (S.mono n.le_succ (S.mem n V))

theorem Steps.part_zero {n k : ℕ} {V : L} (hV : V ∈ A n) (hk : n < k) : part Q k V = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hk)
  change Q (k + 1) V - Q k V = 0
  rw [S.id _ V (S.mono hk.le hV), S.id _ V (S.mono (Nat.lt_succ_iff.1 hk) hV), sub_self]

/-- All parts of a label. -/
noncomputable def Steps.split : L →ₗ[K] ℕ →₀ L where
  toFun V := Finsupp.ofSupportFinite (fun n => part Q n V) (by
    obtain ⟨n, hn⟩ := S.all V
    refine (Set.finite_Iic n).subset fun k hk => ?_
    by_contra h
    exact hk (S.part_zero hn (not_le.1 h)))
  map_add' V V' := by ext n; exact map_add (part Q n) V V'
  map_smul' c V := by ext n; exact map_smul (part Q n) c V

/-- **One map for all degrees.** -/
noncomputable def Steps.glue (J : ℕ → L →ₗ[K] W) : L →ₗ[K] W := Finsupp.lsum ℕ J ∘ₗ S.split

theorem Steps.glue_eq (J : ℕ → L →ₗ[K] W) {n : ℕ} {V : L} (hV : V ∈ A n) : S.glue J V = ∑ k ∈ range (n + 1), J k (part Q k V) := by
  change (S.split V).sum (fun k x => J k x) = _
  refine Finsupp.sum_of_support_subset _ (fun k hk => ?_) _ fun k _ => map_zero _
  by_contra h
  refine (Finsupp.mem_support_iff.1 hk) (S.part_zero hV ?_)
  simpa [Nat.lt_succ_iff] using h

variable {B : ℕ → Submodule K W} (hB : Monotone B) {J : ℕ → L →ₗ[K] W} (low : ∀ n m, m ≤ n → ∀ V ∈ A m, J n V ∈ B m)
include hB low

/-- The glued map respects the filtrations. -/
theorem Steps.glue_mem {n : ℕ} {V : L} (hV : V ∈ A n) : S.glue J V ∈ B n := by
  rw [S.glue_eq J hV]
  exact (B n).sum_mem fun k hk => hB (Nat.lt_succ_iff.1 (mem_range.1 hk)) (low k k le_rfl _ (S.part_mem k V))

/-- **The glued map loses nothing.** -/
theorem Steps.glue_full {N : Submodule K W} (full : ∀ n, B n ≤ (A n).map (J n) ⊔ N) : ∀ n, B n ≤ (A n).map (S.glue J) ⊔ N
  | 0 => fun y hy => by
    obtain ⟨_, ⟨V, hV, rfl⟩, ν, hν, rfl⟩ := Submodule.mem_sup.1 (full 0 hy)
    refine Submodule.add_mem_sup ⟨V, hV, ?_⟩ hν
    rw [S.glue_eq J hV]
    simp [part, S.id 0 V hV]
  | n + 1 => fun y hy => by
    have ih : B n ≤ (A (n + 1)).map (S.glue J) ⊔ N :=
      (Steps.glue_full full n).trans (sup_le_sup_right (Submodule.map_mono (S.mono n.le_succ)) N)
    obtain ⟨_, ⟨V, hV, rfl⟩, ν, hν, rfl⟩ := Submodule.mem_sup.1 (full (n + 1) hy)
    refine Submodule.add_mem _ ?_ (Submodule.mem_sup_right hν)
    let X := part Q (n + 1) V
    have hX : X ∈ A (n + 1) := S.part_mem _ V
    have eV : V = Q n V + X := by change V = Q n V + (Q (n + 1) V - Q n V); rw [S.id _ V hV]; abel
    have pX : part Q (n + 1) X = X := by
      have q : Q n X = 0 := by
        change Q n (Q (n + 1) V - Q n V) = 0
        rw [S.id _ V hV, map_sub, S.id n _ (S.mem n V), sub_self]
      change Q (n + 1) X - Q n X = X
      rw [q, sub_zero, S.id _ X hX]
    have gX : S.glue J X = ∑ k ∈ range (n + 1), J k (part Q k X) + J (n + 1) X := by rw [S.glue_eq J hX, sum_range_succ, pX]
    have rest : ∑ k ∈ range (n + 1), J k (part Q k X) ∈ B n :=
      (B n).sum_mem fun k hk => hB (Nat.lt_succ_iff.1 (mem_range.1 hk)) (low k k le_rfl _ (S.part_mem k X))
    have e : J (n + 1) V = J (n + 1) (Q n V) + (S.glue J X - ∑ k ∈ range (n + 1), J k (part Q k X)) := by
      rw [gX, add_sub_cancel_left, ← map_add, ← eV]
    rw [e]
    refine Submodule.add_mem _ (ih (low _ n n.le_succ _ (S.mem n V))) (Submodule.sub_mem _ (Submodule.mem_sup_left ⟨X, hX, rfl⟩) (ih rest))

omit S hB low in
/-- The dimension of the labels that are zero modulo `N`. -/
theorem finrank_null {E : Submodule K L} {F N : Submodule K W} [FiniteDimensional K E] [FiniteDimensional K F] {R : L →ₗ[K] W}
    (hR : ∀ V ∈ E, R V ∈ F) (full : F ≤ E.map R ⊔ N) :
    Module.finrank K ↥(E ⊓ N.comap R) + Module.finrank K F = Module.finrank K E + Module.finrank K ↥(F ⊓ N) := by
  let R' : E →ₗ[K] F := (R.domRestrict E).codRestrict F fun V => hR V V.2
  let N' : Submodule K F := N.comap F.subtype
  let g : E →ₗ[K] F ⧸ N' := N'.mkQ ∘ₗ R'
  have sur : Function.Surjective g := by
    intro y
    obtain ⟨⟨y, hy⟩, rfl⟩ := N'.mkQ_surjective y
    obtain ⟨_, ⟨V, hV, rfl⟩, ν, hν, rfl⟩ := Submodule.mem_sup.1 (full hy)
    refine ⟨⟨V, hV⟩, ?_⟩
    refine (Submodule.Quotient.eq N').2 ?_
    change R V - (R V + ν) ∈ N
    simpa using hν
  have r1 := g.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 sur, finrank_top] at r1
  have r2 := N'.finrank_quotient_add_finrank
  have k1 : Module.finrank K (LinearMap.ker g) = Module.finrank K ↥(E ⊓ N.comap R) := by
    have : LinearMap.ker g = (E ⊓ N.comap R).comap E.subtype := by
      ext V
      simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.mem_inf, Submodule.coe_subtype, V.2, true_and]
      exact Submodule.Quotient.mk_eq_zero N'
    rw [this]
    exact (Submodule.comapSubtypeEquivOfLe inf_le_left).finrank_eq
  have k2 : Module.finrank K N' = Module.finrank K ↥(F ⊓ N) := by
    have : N' = (F ⊓ N).comap F.subtype := by ext V; simp [N']
    rw [this]
    exact (Submodule.comapSubtypeEquivOfLe inf_le_left).finrank_eq
  omega

/-- **As many labels are null as in the model.** `ι n` and `N₀ n` are the free theory, `R` and `N` the interacting one. The free data may depend on `n`:
in the note they are written in coordinates that change with the dimension. -/
theorem Steps.null_count {N : Submodule K W} {N₀ : ℕ → Submodule K W} {ι : ℕ → L →ₗ[K] W} [∀ n, FiniteDimensional K (A n)]
    [∀ n, FiniteDimensional K (B n)] (full : ∀ n, B n ≤ (A n).map (J n) ⊔ N) (hι : ∀ n, ∀ V ∈ A n, ι n V ∈ B n)
    (fullι : ∀ n, B n ≤ (A n).map (ι n) ⊔ N₀ n) (dim : ∀ n, Module.finrank K ↥(B n ⊓ N) = Module.finrank K ↥(B n ⊓ N₀ n)) (n : ℕ) :
    Module.finrank K ↥(A n ⊓ N.comap (S.glue J)) = Module.finrank K ↥(A n ⊓ (N₀ n).comap (ι n)) := by
  have h1 := finrank_null (E := A n) (F := B n) (N := N) (fun V hV => S.glue_mem hB low hV) (S.glue_full hB low full n)
  have h2 := finrank_null (E := A n) (F := B n) (N := N₀ n) (hι n) (fullι n)
  have := dim n
  omega

end OneChoice
