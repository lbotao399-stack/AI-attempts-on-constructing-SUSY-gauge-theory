import TargetWardExponential.Blocks

/-! When the numerical contact vanishes across a cut, its exponential factors with the original Koszul sign on every subword. -/

namespace TargetWardExponential
noncomputable section
open Finset TargetGradedClusters
open scoped ComplexConjugate
variable {J : Type*} [LinearOrder J]
variable (p : J → Bool)
variable [Fintype J]
variable {L S : Finset J} {A : J → Table J} {u Z b : Table J}
def Separate (D : Finset J) (u : Table J) := ∀ s, Crosses D s → u s = 0

theorem split_sum {D : Finset J} (z : u ∅ = 0) (e : Separate D u) :
    u = restrictTo D u + restrictTo Dᶜ u := by
  funext s
  rw [Pi.add_apply,restrictTo,restrictTo]
  by_cases a : s ⊆ D
  · rw [if_pos a]
    by_cases b : s ⊆ Dᶜ
    · have g : s = ∅ := eq_empty_iff_forall_notMem.mpr fun i h =>
        (mem_compl.mp (b h)) (a h)
      simp [g,z]
    simp [b]
  by_cases b : s ⊆ Dᶜ
  · rw [if_neg a,if_pos b,zero_add]
  rw [if_neg a,if_neg b,zero_add]
  obtain ⟨i,hi,c⟩ := not_subset.mp a
  obtain ⟨j,hj,d⟩ := not_subset.mp b
  exact e s ⟨⟨j,hj,by simpa using d⟩,⟨i,hi,c⟩⟩

theorem split_exp {D : Finset J} (z : u ∅ = 0) (h : Pure p u) (e : Separate D u) :
    expTable p u = splitValue p D (expTable p u) := by
  rw [factored,restrict_exp,restrict_exp,
    ← exp_add p (F:=restrictTo D u) (G:=restrictTo Dᶜ u)
      (by simp [restrictTo,z]) (by simp [restrictTo,z]) (pure_part p h _) (pure_part p h _),
    ← split_sum z e]

theorem half_coefficients {D : Finset J} (z : u ∅ = 0) (h : Pure p u) (e : Separate D u)
    (s : Finset J) :
    expTable p (-u) s =
      shuffle p (s ∩ D) (s \ D) * expTable p (-u) (s ∩ D) * expTable p (-u) (s \ D) :=
  congrFun (split_exp p (D:=D) (by simp [z]) (even_neg p h)
    (fun t w => by simp [e t w])) s

end
end TargetWardExponential

#print axioms TargetWardExponential.Separate
#print axioms TargetWardExponential.split_sum
#print axioms TargetWardExponential.split_exp
#print axioms TargetWardExponential.half_coefficients
