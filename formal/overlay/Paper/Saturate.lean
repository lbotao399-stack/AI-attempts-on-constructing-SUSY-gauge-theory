import Paper.DoubleIntegral

/-! # Saturating a skew Gaussian by reading its null space

If evaluation at the inserted components is a bijection on the kernel,
the complementary skew matrix is nonsingular. This argument uses the
transpose pairing, without a Hermitian conjugation. -/

namespace Paper.Berezin
open Matrix
noncomputable section
variable {n : Type} [Fintype n] [DecidableEq n] {k r : ℕ}
    (A : Matrix n n ℂ) (a : Aᵀ = -A)

include a in
omit [DecidableEq n] in
lemma complement (e : ((Fin k × Bool) ⊕ Fin r) ≃ n)
    (uniq : ∀ v, A *ᵥ v=0 → (∀ j, v (e (.inr j))=0) → v=0)
    (onto : ∀ w : Fin r → ℂ, ∃ v, A *ᵥ v=0 ∧ ∀ j, v (e (.inr j))=w j) :
    (A.submatrix (fun i => e (.inl i)) (fun i => e (.inl i))).det ≠ 0 := by
  intro h
  obtain ⟨x,hx,z⟩ := exists_mulVec_eq_zero_iff.mpr h
  let u : n → ℂ := (Sum.elim x (fun _ => 0)) ∘ e.symm
  have ul (i) : u (e (.inl i)) = x i := by simp [u]
  have ur (j) : u (e (.inr j)) = 0 := by simp [u]
  have l (i) : (A *ᵥ u) (e (.inl i))=0 := by
    rw [mulVec,dotProduct,← e.sum_comp]
    simpa only [Fintype.sum_sum_type,ul,ur,mul_zero,Finset.sum_const_zero,add_zero]
      using (show (∑ j, A (e (.inl i)) (e (.inl j)) * x j)=0 from congrFun z i)
  have g (j) : (A *ᵥ u) (e (.inr j))=0 := by
    obtain ⟨v,hv,t⟩ := onto (Pi.single j 1)
    have w : v ⬝ᵥ (A *ᵥ u)=0 := by
      rw [dotProduct_mulVec,← mulVec_transpose,a,neg_mulVec,hv,neg_zero,zero_dotProduct]
    rw [dotProduct,← e.sum_comp,Fintype.sum_sum_type] at w
    simp only [l,mul_zero,Finset.sum_const_zero,zero_add,t] at w
    change Pi.single j (1:ℂ) ⬝ᵥ (fun k => (A *ᵥ u) (e (.inr k))) = 0 at w
    rwa [single_dotProduct,one_mul] at w
  have zero : A *ᵥ u=0 := by
    funext i
    obtain ⟨i,rfl⟩ := e.surjective i
    exact Sum.rec l g i
  have e0 := uniq u zero ur
  exact hx (funext fun i => (ul i).symm.trans (congrFun e0 (e (.inl i))))

include a in
/-- Every skew zero mode is detected by the selected generators and
the selected values are freely specifiable. No vacuum division is made. -/
theorem detects (g : Fin r → n) (hg : Function.Injective g)
    (size : Fintype.card n = k*2+r)
    (uniq : ∀ v, A *ᵥ v=0 → (∀ j, v (g j)=0) → v=0)
    (onto : ∀ w : Fin r → ℂ, ∃ v, A *ᵥ v=0 ∧ ∀ j, v (g j)=w j) :
    berezinOn (gaussianOn A * insertion g) ≠ 0 := by
  obtain ⟨e,rfl⟩ := complete g hg size
  have d := complement A a e uniq onto
  intro h
  have m := minor_square e A a
  rw [h] at m
  exact d (by simpa using m.symm)

end
end Paper.Berezin
