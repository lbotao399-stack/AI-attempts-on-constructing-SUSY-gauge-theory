import ExactContacts.CoverSupport

/-!
# Exact spin comparison on the common double cover

The proof is for any link field on the cover, before substituting
the magnetic lift. It also applies to non-nested paths.
-/

noncomputable section
open LatticeGap XuGap.ActualFiniteSU2OverlapU01
namespace ExactContacts.Cover

variable {n : ℕ} [NeZero n]

theorem spin_edge (U : Config n) (μ : Fin 4) (i k : Slot n) :
    shift U μ i k = spinSeam i.1 μ * Magnetic.coverShift U μ i k := by
  unfold shift Magnetic.coverShift
  split <;> simp

theorem spin_edge_star (U : Config n) (μ : Fin 4) (i k : Slot n) :
    star (shift U μ) i k = spinSeam k.1 μ * star (Magnetic.coverShift U μ) i k := by
  rw [Matrix.star_apply,Matrix.star_apply,spin_edge,star_mul,mul_comm]
  unfold spinSeam
  split <;> simp

theorem diff_sign (U : Config (2*n)) (μ : Fin 4) (i k : Slot (2*n)) (x : Site (2*n))
    {r : ℕ} (b : r + 1 < n) (t : near (coord x μ) (coord k.1 μ) r) :
    wilsonDiff U μ i k * sign x k.1 = sign x i.1 * diff U μ i k := by
  have f : shift U μ i k * sign x k.1 = sign x i.1 * Magnetic.coverShift U μ i k := by
    rw [spin_edge,mul_right_comm]
    by_cases e : Magnetic.coverShift U μ i k = 0
    · rw [e,mul_zero,mul_zero]
    rw [edge e] at t ⊢
    rw [sign_back x i.1 μ b t]
  have g : star (shift U μ) i k * sign x k.1 =
      sign x i.1 * star (Magnetic.coverShift U μ) i k := by
    rw [spin_edge_star,mul_right_comm]
    by_cases e : Magnetic.coverShift U μ k i = 0
    · simp [Matrix.star_apply,e]
    rw [edge e,sign_next x k.1 μ b (Or.inl t)]
  simp only [wilsonDiff,diff,Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply,
    mul_assoc,sub_mul,f,g,mul_sub]
  ring

theorem rows (U : Config (2*n)) (d : List (Fin 4)) (m : ∀ μ, d.count μ < n)
    (i j : Slot (2*n)) :
    spinDiffs U d i j = sign j.1 i.1 * Magnetic.coverDiffs U d i j := by
  induction d generalizing i with
  | nil =>
    by_cases e : i = j
    · subst i; rw [sign_refl,one_mul]; rfl
    simp [spinDiffs,Magnetic.coverDiffs,Matrix.one_apply,e]
  | cons μ d ih =>
    have r : d.count μ + 1 < n := by simpa using m μ
    have p : ∀ ν, d.count ν < n := by
      intro ν
      by_cases e : μ = ν
      · subst ν; omega
      simpa [List.count_cons_of_ne e] using m ν
    change (wilsonDiff U μ * spinDiffs U d) i j =
      sign j.1 i.1 * (diff U μ * Magnetic.coverDiffs U d) i j
    rw [Matrix.mul_apply,Matrix.mul_apply,Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ih p]
    by_cases e : Magnetic.coverDiffs U d k j = 0
    · simp [e]
    rw [← mul_assoc,diff_sign U μ i k j.1 r ((near_swap _ _ _).mp (reach e μ)),mul_assoc]

end ExactContacts.Cover
