import XuGap.AngularMotion

/-!
# Selecting the boost weight of a point primitive

Use finite tensor representations only on point fields. A finite
boost orbit is a finite sum of real exponential weights. The charge
in the chosen frame has weight −1/2. The input primitive can contain
both parities and any of the finitely many weights.
-/

noncomputable section

namespace XuGap

structure PointBoost {V : Type*} [AddCommGroup V] [Module ℂ V] (q : Module.End ℂ V) where
  act : ℝ → Module.End ℂ V
  parity : Module.End ℂ V
  invol : ∀ v, parity (parity v) = v
  odd : ∀ v, parity (q v) = -q (parity v)
  commute : ∀ t v, act t (parity v) = parity (act t v)
  shift : ∀ t v, q (act t v) = (Real.exp (t/2) : ℂ) • act t (q v)
  spectrum : ∀ v, ∃ (s : Finset ℝ) (a : ℝ → V), v = ∑ k ∈ s, a k ∧
    ∀ k ∈ s, ∀ t, act t (a k) = (Real.exp (t*k) : ℂ) • a k

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {q : Module.End ℂ V} (B : PointBoost q)

def PointBoost.Weight (k : ℝ) (v : V) :=
  ∀ t, B.act t v = (Real.exp (t*k) : ℂ) • v

theorem PointBoost.lift_shift (x : V) (h : B.Weight (3/2) (q x)) :
    ∀ t, q (B.act t x) = (Real.exp (t*2) : ℂ) • q x := by
  intro t
  rw [B.shift, h, smul_smul, ← Complex.ofReal_mul, ← Real.exp_add]
  congr 3
  ring

/-- Delete one extraneous eigenvalue at a time by an affine polynomial
in the boost at rapidity one. It fixes the charge image. -/
theorem PointBoost.extract (s : Finset ℝ) (a : ℝ → V)
    (ha : ∀ k ∈ s, B.Weight k (a k))
    (h : ∀ t, q (B.act t (∑ k ∈ s, a k)) =
      (Real.exp (t*2) : ℂ) • q (∑ k ∈ s, a k)) :
    ∃ y, q y = q (∑ k ∈ s, a k) ∧ B.Weight 2 y := by
  classical
  induction s using Finset.induction_on generalizing a with
  | empty =>
    exact ⟨0, by rw [Finset.sum_empty], fun t => by rw [map_zero, smul_zero]⟩
  | @insert k s hk ih =>
    have hs (j) (hj : j ∈ s) := ha j (Finset.mem_insert_of_mem hj)
    have he := ha k (Finset.mem_insert_self _ _)
    simp only [Finset.sum_insert hk] at h ⊢
    by_cases e : k = 2
    · subst k
      have h' (t) : q (B.act t (∑ j ∈ s, a j)) =
          (Real.exp (t*2) : ℂ) • q (∑ j ∈ s, a j) := by
        specialize h t
        rw [map_add, he, map_add, map_smul, map_add, smul_add] at h
        exact add_left_cancel h
      obtain ⟨y,hy,hw⟩ := ih a hs h'
      exact ⟨a 2 + y, by rw [map_add, hy, map_add], fun t => by
        rw [map_add, he, hw, smul_add]⟩
    · let c : ℂ := Real.exp k
      let d : ℂ := (Real.exp 2 : ℂ) - c
      have hd : d ≠ 0 := sub_ne_zero.mpr
        (fun f => e (Real.exp_injective (Complex.ofReal_injective f.symm)))
      let b : ℝ → V := fun j => d⁻¹ • (B.act 1 (a j) - c • a j)
      have hb (j : ℝ) (hj : j ∈ s) : B.Weight j (b j) := by
        intro t
        simp only [b, hs j hj 1, map_smul, map_sub, hs j hj t]
        module
      have eq : q (∑ j ∈ s, b j) = q (a k + ∑ j ∈ s, a j) := by
        have r := h 1
        have he₁ : B.act 1 (a k) = c • a k := by simpa only [one_mul] using he 1
        rw [one_mul] at r
        have hb' : (∑ j ∈ s, b j) =
            d⁻¹ • (B.act 1 (a k + ∑ j ∈ s, a j) - c • (a k + ∑ j ∈ s, a j)) := by
          rw [map_add, he₁, smul_add, add_sub_add_left_eq_sub, map_sum,
            Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.smul_sum]
        rw [hb', map_smul, map_sub, r, map_smul, ← sub_smul]
        exact inv_smul_smul₀ hd _
      have h' (t) : q (B.act t (∑ j ∈ s, b j)) =
          (Real.exp (t*2) : ℂ) • q (∑ j ∈ s, b j) := by
        rw [B.shift, eq, ← h t, B.shift]
      obtain ⟨y,hy,hw⟩ := ih b hb h'
      exact ⟨y,hy.trans eq,hw⟩

theorem PointBoost.select (x : V) (h : B.Weight (3/2) (q x))
    (ho : B.parity (q x) = -q x) :
    ∃ y, q y = q x ∧ B.Weight 2 y ∧ B.parity y = y := by
  obtain ⟨s,a,e,ha⟩ := B.spectrum x
  have hs := B.lift_shift x h
  rw [e] at hs
  obtain ⟨u,hu,hw⟩ := B.extract s a ha hs
  rw [← e] at hu
  refine ⟨(1/2:ℂ) • (u + B.parity u), ?_, ?_, ?_⟩
  · have hp := B.odd u
    rw [hu, ho, neg_inj] at hp
    rw [map_smul, map_add, hu, ← hp]
    module
  · intro t
    rw [map_smul, map_add, B.commute, hw, map_smul, ← smul_add, smul_comm]
  · rw [map_smul, map_add, B.invol, add_comm]

end XuGap
