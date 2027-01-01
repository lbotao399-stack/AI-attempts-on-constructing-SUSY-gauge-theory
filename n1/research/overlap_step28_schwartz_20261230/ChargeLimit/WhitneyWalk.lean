import ChargeLimit.WhitneyNorm

/-! A corner displacement uses at most four unit differences.
Telescoping works at an arbitrary starting site and through every seam. -/
noncomputable section
open Paper
namespace ChargeLimit.Whitney
variable {N : ℕ+} {i j k : Fin 4}

variable {b c : Bit} {x y : Lattice N}

variable {A B : Edges N} {a : Edges (N*2)} {F G : Faces N} {f g : Scalar N}

lemma offset_eq (b : Bit) :
    offset (N:=N) b = ∑ i, if b i then unitStep i else 0 := by
  funext k
  rw [Finset.sum_apply,Finset.sum_eq_single k]
  · split <;> rename_i h <;> simp [offset,h,unitStep]
  · intro j _ h
    split <;> simp [unitStep,Ne.symm h]
  simp

variable {C : ℝ}

lemma walk (v : Sites N → ℝ) (hc : 0 ≤ C)
    (h : ∀ x i, |v (x+unitStep i) - v x| ≤ C)
    (x : Sites N) (b : Bit) : |v (x+offset b) - v x| ≤ 4 * C := by
  let step (i : Fin 4) : Sites N := if b i then unitStep i else 0
  have hu (s : Finset (Fin 4)) :
      |v (x+∑ i ∈ s, step i) - v x| ≤ s.card * C := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      let y := x + ∑ j ∈ s, step j
      have he : |v (y + step i) - v y| ≤ C := by
        unfold step
        split
        · exact h _ _
        simpa using hc
      rw [Finset.card_insert_of_notMem hi,Finset.sum_insert hi,
        add_comm (step i),← add_assoc,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      exact (abs_sub_le _ (v y) _).trans ((add_le_add he ih).trans_eq (add_comm _ _))
  rw [offset_eq]
  simpa using hu Finset.univ

lemma dot_sub (f g h : Scalar N) : dot f (g-h) = dot f g - dot f h := by
  simp only [dot,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]

lemma dot_self (f : Scalar N) : dot f f = mass f := by simp only [mass,dot,sq]

lemma cancel_size (hc : 0 ≤ C) (h : (size f)^2 ≤ C * size f) : size f ≤ C := by
  rcases (size_nonneg f).eq_or_lt with e|hp
  · rwa [← e]
  exact le_of_mul_le_mul_right (by rwa [← sq]) hp

end ChargeLimit.Whitney
