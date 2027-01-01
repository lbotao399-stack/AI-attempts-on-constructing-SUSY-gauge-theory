import ComponentBound.Component

/-! Choose one of the 24 orders of the coordinate axes and traverse the signed integral displacements in that order. This is the lifted path before reducing modulo the period. -/
namespace XuGap.TreePaths
noncomputable section
open scoped BigOperators

open ActualNativeSignedRootedPredictor851 ActualNativeCanonicalLiftPath851
open ActualNativeFaceSelectorBall851 (Index)
open List
variable {i j : Fin 4} {v w : Index} {a : List (Fin 4)} {p q : List Step}

def traverse (a : List (Fin 4)) (v : Index) :=
  a.flatMap fun i => axisRoute i (v i)

theorem step (i : Fin 4) (a : List (Fin 4)) (v : Index) :
    traverse (i::a) v = axisRoute i (v i) ++ traverse a v := rfl

theorem agree (e : ∀ i ∈ a, v i = w i) : traverse a v = traverse a w := by
  induction a with
  | nil => rfl
  | cons i a ih =>
    rw [step,step,e i (mem_cons_self ..),ih (fun j hj => e j (mem_cons_of_mem _ hj))]

theorem sum (h : a.Nodup) (v : Index) (j : Fin 4) :
    signedNet (traverse a v) j = if j ∈ a then v j else 0 := by
  induction a with
  | nil => simp [traverse,signedNet]
  | cons i a ih =>
    obtain ⟨hi,ha⟩ := nodup_cons.mp h
    rw [step,signedNet_append,axisRoute_net,ih ha]
    by_cases e : i = j
    · subst j
      simp [hi]
    · simp [e,Ne.symm e]

theorem net (τ : Equiv.Perm (Fin 4)) (v : Index) :
    signedNet (traverse (ofFn τ) v) = v := by
  funext j
  rw [sum (nodup_ofFn.mpr τ.injective),if_pos (mem_ofFn.mpr (τ.surjective j))]

theorem length (a : List (Fin 4)) (v : Index) {b : ℕ} (bound : ∀ i, |v i| ≤ (b:ℤ)) :
    (traverse a v).length ≤ a.length*b := by
  induction a with
  | nil => simp [traverse]
  | cons i a ih =>
    have h := abs_le.mp (bound i)
    rw [step,length_append,axisRoute,length_replicate,length_cons,Nat.succ_mul]
    omega

end
end XuGap.TreePaths
#print axioms XuGap.TreePaths.traverse
#print axioms XuGap.TreePaths.step
#print axioms XuGap.TreePaths.agree
#print axioms XuGap.TreePaths.sum
#print axioms XuGap.TreePaths.net
#print axioms XuGap.TreePaths.length
