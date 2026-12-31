import OddVacuum.Entries

/-! Refine the root extraction in SeaDisk.Extract by recording the exact shape of each extracted factor. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexOrder
open Polynomial SeaDisk
namespace OddVacuum

def SimpleFactor (R : ℂ[X]) : Prop :=
  R = X ∨ ∃ c : ℂ, 0 ≤ c ∧ R = X^2 + C c

variable {P R : ℂ[X]}

theorem extract (h : Mirrored P) (a : Axial P) (d : 0 < P.natDegree) :
    ∃ R : ℂ[X], SimpleFactor R ∧ (∃ x : ℝ, 0 < x ∧ R.eval 1 = (x:ℂ)) ∧
      0 < R.natDegree ∧ Mirrored R ∧ R ∣ P := by
  obtain ⟨z,w⟩ := IsAlgClosed.exists_root P (natDegree_pos_iff_degree_pos.mp d).ne'
  by_cases n : z = 0
  · subst z
    refine ⟨X,Or.inl rfl,⟨1,zero_lt_one,by simp⟩,by simp,mirror_X,?_⟩
    simpa using dvd_iff_isRoot.mpr w
  have b := a z w
  refine ⟨X^2+C (-(z^2)),Or.inr ⟨_,b,rfl⟩,⟨1+‖-(z^2)‖,by positivity,?_⟩,?_,
    mirror_quad _,split_opposite h w n⟩
  · rw [eval_add,eval_pow,eval_X,eval_C,one_pow,Complex.ofReal_add,
      Complex.ofReal_one,← axis_norm b]
  · rw [natDegree_X_pow_add_C]
    decide

theorem advance (w : SimpleFactor R) (p : Bright P) (h : Stride (entries P)) :
    Stride (entries (R * P)) := by
  rcases w with rfl | ⟨z,b,rfl⟩
  · exact step_X p h
  · exact step_quad p h b

end OddVacuum

#print axioms OddVacuum.extract
#print axioms OddVacuum.advance
