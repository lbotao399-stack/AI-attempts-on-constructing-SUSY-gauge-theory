import WardLib.Tens

noncomputable section

open scoped ComplexConjugate InnerProductSpace

open Complex Matrix Filter Topology

/-! A map into a vector space all of whose coordinates are polynomials has finitely many nonzero coordinates (Baire).
So it factors through the tensors of `Tens`. Used by T10. -/

namespace GoT.WardLib.Tens

variable {σ : Type} [Fintype σ]

theorem dense_ne (p : MvPolynomial σ ℂ) (h : p ≠ 0) : Dense {x : σ → ℂ | p.eval x ≠ 0} := by
  obtain ⟨y, hy⟩ : ∃ y, p.eval y ≠ 0 := by
    by_contra k
    push Not at k
    exact h (MvPolynomial.funext fun x => by simp [k x])
  intro x
  let q : Polynomial ℂ := MvPolynomial.aeval (fun i => Polynomial.C (x i) + Polynomial.X * Polynomial.C (y i - x i)) p
  have hq (t : ℂ) : q.eval t = p.eval (x + t • (y - x)) := by
    have := MvPolynomial.map_aeval (fun i => Polynomial.C (x i) + Polynomial.X * Polynomial.C (y i - x i))
      (Polynomial.evalRingHom t) p
    simp only [Polynomial.coe_evalRingHom] at this
    rw [show q.eval t = _ from this, MvPolynomial.eval, MvPolynomial.eval₂Hom_congr]
    · ext; simp
    · ext i; simp
    · rfl
  have q0 : q ≠ 0 := fun e => hy (by have := hq 1; rw [e] at this; simpa using this.symm)
  have d : Dense ({t | q.eval t = 0}ᶜ : Set ℂ) := by
    refine Set.Countable.dense_compl ℂ (Set.Finite.countable ?_)
    exact (q.roots.toFinset.finite_toSet).subset fun t ht => by simpa [q0] using ht
  have c : Continuous fun t : ℂ => x + t • (y - x) := by fun_prop
  have m : (fun t : ℂ => x + t • (y - x)) 0 ∈ closure ((fun t : ℂ => x + t • (y - x)) '' {t | q.eval t = 0}ᶜ) :=
    image_closure_subset_closure_image c ⟨0, d 0, rfl⟩
  simp only [zero_smul, add_zero] at m
  refine closure_mono ?_ m
  rintro _ ⟨t, ht, rfl⟩
  change p.eval _ ≠ 0
  rw [← hq]; exact ht

theorem finite_coords {L ι : Type*} [AddCommGroup L] [Module ℂ L] (b : Module.Basis ι ℂ L) (F : (σ → ℂ) → L)
    (p : ι → MvPolynomial σ ℂ) (h : ∀ i x, b.repr (F x) i = (p i).eval x) : {i | p i ≠ 0}.Finite := by
  by_contra k
  let f := Set.Infinite.natEmbedding _ k
  have d := dense_iInter_of_isOpen_nat (f := fun n => {x : σ → ℂ | (p (f n)).eval x ≠ 0})
    (fun n => isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const) (fun n => dense_ne _ (f n).2)
  obtain ⟨x, hx⟩ := d.nonempty
  rw [Set.mem_iInter] at hx
  refine Set.infinite_of_injective_forall_mem (f := fun n => (f n : ι)) (s := ↑(b.repr (F x)).support)
    (fun a c e => f.injective (Subtype.ext e)) (fun n => ?_) (Finset.finite_toSet _)
  simp only [Finset.mem_coe, Finsupp.mem_support_iff, h]
  exact hx n

/-- Finitely many polynomials have one common degree. -/
theorem polys {κ : Type*} [Finite κ] (p : κ → MvPolynomial (Fin 4 ⊕ Fin 4) ℂ) : ∀ᶠ D in atTop, ∃ ℓ : κ → E D →ₗ[ℂ] ℂ,
    ∀ k w η, ℓ k (ten D (pt w η)) = (p k).eval (Sum.elim w η) := by
  have : ∀ᶠ D in atTop, ∀ k, ∃ ℓ : E D →ₗ[ℂ] ℂ, ∀ w η, ℓ (ten D (pt w η)) = (p k).eval (Sum.elim w η) :=
    eventually_all.mpr fun k => by
      obtain ⟨A, hA⟩ := poly (p k)
      exact eventually_atTop.mpr ⟨A, hA⟩
  filter_upwards [this] with D hD
  choose ℓ h using hD
  exact ⟨ℓ, h⟩

theorem factor {L : Type*} [AddCommGroup L] [Module ℂ L] (F : (Fin 4 → ℂ) → (Fin 4 → ℂ) → L)
    (h : ∀ ℓ : L →ₗ[ℂ] ℂ, ∃ p : MvPolynomial (Fin 4 ⊕ Fin 4) ℂ, ∀ w η, ℓ (F w η) = p.eval (Sum.elim w η)) :
    ∀ᶠ D in atTop, ∃ Φ : E D →ₗ[ℂ] L, ∀ w η, Φ (ten D (pt w η)) = F w η := by
  classical
  let b := Module.Basis.ofVectorSpace ℂ L
  choose p hp using fun i => h (b.coord i)
  have e (x : Fin 4 ⊕ Fin 4 → ℂ) : Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) = x := by ext i; rcases i with i | i <;> rfl
  have fin := finite_coords b (fun x => F (x ∘ Sum.inl) (x ∘ Sum.inr)) p fun i x => by
    have := hp i (x ∘ Sum.inl) (x ∘ Sum.inr)
    rw [e] at this
    exact this
  have := fin.to_subtype
  have f' := Fintype.ofFinite {i | p i ≠ 0}
  filter_upwards [polys fun k : {i | p i ≠ 0} => p k] with D ⟨ℓ, hℓ⟩
  refine ⟨∑ k, (ℓ k).smulRight (b k), fun w η => ?_⟩
  apply b.repr.injective
  ext i
  simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, hℓ, map_sum, map_smul, Finsupp.coe_finset_sum,
    Finset.sum_apply, Finsupp.smul_apply, Module.Basis.repr_self, smul_eq_mul]
  have hi : b.repr (F w η) i = _ := hp i w η
  rw [hi]
  by_cases k : p i = 0
  · rw [k, map_zero]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Finsupp.single_apply, if_neg (fun e => j.2 (by rw [e]; exact k)), mul_zero]
  · rw [Finset.sum_eq_single (⟨i, k⟩ : {i | p i ≠ 0})]
    · simp
    · intro j _ hj
      rw [Finsupp.single_apply, if_neg (fun e => hj (Subtype.ext e)), mul_zero]
    · exact fun hn => (hn (Finset.mem_univ _)).elim

end GoT.WardLib.Tens
