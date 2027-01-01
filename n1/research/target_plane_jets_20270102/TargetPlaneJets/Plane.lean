import TargetPlaneJets.Sector

/-! Give all and only the conserving momentum arrays in 4(n+1) dimensions, including a singleton at zero momentum. -/

namespace TargetPlaneJets
noncomputable section
open Filter Topology
open scoped SchwartzMap ContDiff
open Step16Joint TargetEnclosingTest TargetGradedClusters
variable {n : ℕ} {V : Type*}
abbrev Momentum (n : ℕ) := Fin (n+1) → Chart 4

def Conserving (P : Momentum n) := ∀ μ, (∑ j, P j μ) = 0

def insertOrigin (p : Chart (4*n)) : Momentum n :=
  Fin.cons (fun μ => -∑ j : Fin n, positionBlock p j μ) (positionBlock p)

def forgetOrigin (P : Momentum n) : Chart (4*n) :=
  fun i => P (finProdFinEquiv.symm i).2.succ (finProdFinEquiv.symm i).1

theorem insert_zero (p : Chart (4*n)) (μ : Fin 4) :
    insertOrigin p 0 μ = -∑ j : Fin n, positionBlock p j μ := by simp [insertOrigin]

theorem insert_succ (p : Chart (4*n)) (j : Fin n) :
    insertOrigin p j.succ = positionBlock p j := by simp [insertOrigin]

theorem conserving (p : Chart (4*n)) : Conserving (insertOrigin p) := by
  intro μ
  simp only [Fin.sum_univ_succ,insert_zero,insert_succ,neg_add_cancel]

theorem forget_insert (p : Chart (4*n)) : forgetOrigin (insertOrigin p) = p := by
  ext i
  simp only [forgetOrigin,insert_succ,positionBlock,Prod.mk.eta,Equiv.apply_symm_apply]

theorem insert_forget {P : Momentum n} (h : Conserving P) : insertOrigin (forgetOrigin P) = P := by
  have v (j : Fin n) (μ : Fin 4) : positionBlock (forgetOrigin P) j μ = P j.succ μ := by
    simp [positionBlock,forgetOrigin]
  ext j μ
  cases j using Fin.cases with
  | zero =>
    rw [insert_zero]
    simp only [v]
    exact (eq_neg_of_add_eq_zero_left (by simpa only [Fin.sum_univ_succ] using h μ)).symm
  | succ j => rw [insert_succ,v]

def planeEquiv (n : ℕ) : Chart (4*n) ≃ {P : Momentum n // Conserving P} where
  toFun p := ⟨insertOrigin p,conserving p⟩
  invFun P := forgetOrigin P.val
  left_inv := forget_insert
  right_inv P := Subtype.ext (insert_forget P.property)

end
end TargetPlaneJets

#print axioms TargetPlaneJets.Momentum
#print axioms TargetPlaneJets.Conserving
#print axioms TargetPlaneJets.insertOrigin
#print axioms TargetPlaneJets.forgetOrigin
#print axioms TargetPlaneJets.insert_zero
#print axioms TargetPlaneJets.insert_succ
#print axioms TargetPlaneJets.conserving
#print axioms TargetPlaneJets.forget_insert
#print axioms TargetPlaneJets.insert_forget
#print axioms TargetPlaneJets.planeEquiv
