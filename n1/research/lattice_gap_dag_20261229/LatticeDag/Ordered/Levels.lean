import LatticeDag.OneMap

/-!
# One map for all dimensions, for ordered and for plain fields together

The notes normalize the new labels of each dimension at an own small scale, chosen before any subsequence [`n1/research/one_renormalization_20261230`,
Lemma 1], and #1884 changes the lower subtractions to pass from ordered to plain polynomials. Here both are done with the same splitting of the labels: from
covariant maps `A k` (plain) and `B k` (ordered), one pair for each dimension, `exists_levels` makes one pair `R`, `R'` for all dimensions. The two are covariant,
the field of a label in `R` and in `R'` is the same sum over the dimensions, and `R'` has all fields as soon as each `B k` has them up to its own dimension.
-/

noncomputable section
open scoped BigOperators
open LatticeGap LatticeDag.Symmetry

namespace LatticeDag.OneMap
variable {tr : Trajectory}

/-- Projections onto the labels up to each dimension that commute with the reflections and with parity. -/
structure Split (p : ℕ → Label →ₗ[ℂ] Label) : Prop where
  mem : ∀ k V, p k V ∈ Label.dim k
  id : ∀ k, ∀ V ∈ Label.dim k, p k V = V
  refl : ∀ k μ V, p k (lrefl μ V) = lrefl μ (p k V)
  par : ∀ k V, p k (lpar V) = lpar (p k V)

theorem exists_split : ∃ p, Split p := by
  choose p hp pr pp using exists_proj
  exact ⟨p, fun k => (hp k).1, fun k => (hp k).2, pr, pp⟩

theorem Split.dim {p : ℕ → Label →ₗ[ℂ] Label} (hp : Split p) (k n : ℕ) {V : Label} (hV : V ∈ Label.dim n) : p k V ∈ Label.dim n := by
  rcases le_total k n with h | h
  · exact dim_mono h (hp.mem k V)
  · rwa [hp.id k V (dim_mono h hV)]

/-- One covariant map from the maps `A k`. -/
theorem exists_glued {p : ℕ → Label →ₗ[ℂ] Label} (hp : Split p) (A : ℕ → Renormalization tr) (hA : ∀ k, Covariant (A k)) :
    ∃ R : Renormalization tr, Covariant R ∧ ∀ k, ∀ V ∈ Label.dim k, fam R V = glued (fun k => fam (A k)) p k V := by
  set S : ℕ → Label →ₗ[ℂ] Fam := fun k => fam (A k)
  have Qren : ∀ k, IsRen tr (glued S p k) := fun k => by
    induction k with
    | zero => exact isRen_fam _
    | succ k ih => exact fun n V hV => (ih n _ (hp.dim k n hV)).add (isRen_fam (A (k + 1)) n _ (sub_mem hV (hp.dim k n hV)))
  have Qr : ∀ k μ V, glued S p k (lrefl μ V) = frefl μ (glued S p k V) := fun k μ => by
    induction k with
    | zero => exact (hA 0).refl μ
    | succ k ih => intro V; rw [glued_succ, glued_succ, hp.refl, ih, ← map_sub, (hA (k + 1)).refl, map_add]
  have Qp : ∀ k V, glued S p k (lpar V) = fpar (glued S p k V) := fun k => by
    induction k with
    | zero => exact (hA 0).par
    | succ k ih => intro V; rw [glued_succ, glued_succ, hp.par, ih, ← map_sub, (hA (k + 1)).par, map_add]
  have Qstep : ∀ k, ∀ V ∈ Label.dim (0 + k), glued S p (k + 1) V = glued S p k V := fun k V hV => by
    rw [zero_add] at hV
    rw [glued_succ, hp.id k V hV, sub_self, map_zero, add_zero]
  obtain ⟨M, hM⟩ := exists_glue 0 _ Qstep
  simp only [zero_add] at hM
  have Mren : IsRen tr M := fun n V hV => by rw [hM n V hV]; exact Qren n n V hV
  obtain ⟨R, rfl⟩ := Mren.exists_ren
  refine ⟨R, ⟨fun μ V => ?_, fun V => ?_⟩, hM⟩
  · obtain ⟨k, hk⟩ := exists_dim V
    rw [hM k _ (lrefl_dim μ hk), hM k V hk, Qr]
  · obtain ⟨k, hk⟩ := exists_dim V
    rw [hM k _ (lpar_dim hk), hM k V hk, Qp]

/-- The parts of a label. They do not depend on the maps. -/
theorem glued_parts {p : ℕ → Label →ₗ[ℂ] Label} (hp : Split p) (k : ℕ) : ∀ V ∈ Label.dim k, ∃ W : ℕ → Label, (∀ j, W j ∈ Label.dim j) ∧
    ∀ S : ℕ → Label →ₗ[ℂ] Fam, glued S p k V = ∑ j ∈ Finset.range (k + 1), S j (W j) := by
  induction k with
  | zero =>
    intro V hV
    refine ⟨fun j => if j = 0 then V else 0, fun j => ?_, fun S => by simp [glued]⟩
    by_cases h : j = 0
    · subst h; simpa using hV
    · simp [h]
  | succ k ih =>
    intro V hV
    obtain ⟨W, hW, e⟩ := ih (p k V) (hp.mem k V)
    refine ⟨Function.update W (k + 1) (V - p k V), fun j => ?_, fun S => ?_⟩
    · by_cases h : j = k + 1
      · subst h; simpa using sub_mem hV (hp.dim k _ hV)
      · simpa [h] using hW j
    · rw [glued_succ, e S, Finset.sum_range_succ (n := k + 1), Function.update_self]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Function.update_of_ne (Finset.mem_range.1 hj).ne]

/-- **The two choices can be made together.** `A k` are plain and `B k` ordered fields for the labels of dimension up to `k / 2`, all covariant. Then there is one plain map `R` and one ordered
map `R'` for all dimensions, both covariant, and
* `parts`: the field of a label is the same combination of the `A k` in `R` as of the `B k` in `R'`. So the step from `B` to `A` gives the step from `R'` to `R`;
* `all`: let `𝒱 n` be the fields of dimension up to `n / 2` and `𝒩` those that are 0 in one limit functional. If each `B n` gives all of `𝒱 n` modulo `𝒩`,
  then `R'` does so for every `n`. This holds for every limit functional with the same `R'`. -/
theorem exists_levels (A B : ℕ → Renormalization tr) (hA : ∀ k, Covariant (A k)) (hB : ∀ k, Covariant (B k)) :
    ∃ R R' : Renormalization tr, Covariant R ∧ Covariant R' ∧
      (∀ n, ∀ V ∈ Label.dim n, ∃ W : ℕ → Label, (∀ j, W j ∈ Label.dim j) ∧ fam R V = ∑ j ∈ Finset.range (n + 1), fam (A j) (W j) ∧
        fam R' V = ∑ j ∈ Finset.range (n + 1), fam (B j) (W j)) ∧
      ∀ (𝒱 : ℕ → Submodule ℂ Fam) (𝒩 : Submodule ℂ Fam), (∀ k n, ∀ V ∈ Label.dim n, fam (B k) V ∈ 𝒱 n) →
        (∀ n, 𝒱 n ≤ (Label.dim n).map (fam (B n)) ⊔ 𝒩) → ∀ n, 𝒱 n ≤ (Label.dim n).map (fam R') ⊔ 𝒩 := by
  obtain ⟨p, hp⟩ := exists_split
  obtain ⟨R, cR, eR⟩ := exists_glued hp A hA
  obtain ⟨R', cR', eR'⟩ := exists_glued hp B hB
  refine ⟨R, R', cR, cR', fun n V hV => ?_, fun 𝒱 𝒩 mem full n => ?_⟩
  · obtain ⟨W, hW, e⟩ := glued_parts hp n V hV
    exact ⟨W, hW, by rw [eR n V hV, e], by rw [eR' n V hV, e]⟩
  · induction n with
    | zero =>
      refine (full 0).trans (sup_le_sup_right ?_ _)
      rintro _ ⟨V, hV, rfl⟩
      exact ⟨V, hV, eR' 0 V hV⟩
    | succ n ih =>
      refine (full (n + 1)).trans (sup_le ?_ le_sup_right)
      rintro _ ⟨V, hV, rfl⟩
      have hX : V - p n V ∈ Label.dim (n + 1) := sub_mem hV (hp.dim n _ hV)
      have e : fam R' (V - p n V) = fam (B (n + 1)) (V - p n V) := by
        rw [eR' _ _ hX, glued_succ, map_sub (p n), hp.id n _ (hp.mem n V), sub_self, map_zero, zero_add, sub_zero]
      have old := ih (mem (n + 1) n _ (hp.mem n V))
      have : fam (B (n + 1)) V = fam R' (V - p n V) + fam (B (n + 1)) (p n V) := by rw [e, ← map_add, sub_add_cancel]
      rw [this]
      exact add_mem (Submodule.mem_sup_left ⟨_, hX, rfl⟩)
        (sup_le_sup_right (Submodule.map_mono (dim_mono (Nat.le_succ n))) _ old)

end LatticeDag.OneMap
