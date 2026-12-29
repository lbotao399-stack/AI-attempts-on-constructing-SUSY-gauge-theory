import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic

/-! Actual scalar Taylor term force derivative selects each physical
coordinate occurrence independently. Repeated marks are not collapsed,
and the noncommuting color/transport tensor coefficient is extracted
before this ordinary scalar-coordinate product. -/
noncomputable section
namespace XuGap.ActualStationaryScalarForceOccurrence948
open scoped BigOperators

variable {I:Type*}[DecidableEq I]

def markedWord (k:ℕ) (p:Fin k→I) (c:ℝ) (x:I→ℝ):ℝ:=
  c*∏ i,x (p i)

def forceWord (k:ℕ) (p:Fin k→I) (c:ℝ) (x:I→ℝ) (e:I):ℝ:=
  c*∑ i:Fin k,if p i=e then ∏ j ∈ Finset.univ.erase i,x (p j) else 0

theorem marked_force_exact (k:ℕ) (p:Fin k→I) (c:ℝ) (x:I→ℝ) (e:I):
    HasDerivAt (fun t:ℝ=>markedWord k p c (fun i=>x i+t*(if i=e then 1 else 0)))
      (forceWord k p c x e) 0:=by
  have h (i:Fin k):HasDerivAt (fun t:ℝ=>x (p i)+t*(if p i=e then 1 else 0))
      (if p i=e then 1 else 0) 0:=by
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const (if p i=e then (1:ℝ) else 0)).const_add (x (p i))
  have hp:HasDerivAt (fun t:ℝ=>∏ i:Fin k,(x (p i)+t*(if p i=e then 1 else 0)))
      (∑ i:Fin k,(∏ j ∈ Finset.univ.erase i,x (p j))*(if p i=e then 1 else 0)) 0:=by
    simpa [smul_eq_mul] using (HasDerivAt.finset_prod (u:=Finset.univ) (fun i _=>h i))
  have he:(∑ i:Fin k,(∏ j ∈ Finset.univ.erase i,x (p j))*(if p i=e then 1 else 0))=
      ∑ i:Fin k,if p i=e then ∏ j ∈ Finset.univ.erase i,x (p j) else 0:=by
    apply Finset.sum_congr rfl
    intro i _
    split <;> simp_all
  rw [he] at hp
  exact hp.const_mul c

end XuGap.ActualStationaryScalarForceOccurrence948
end
#print axioms XuGap.ActualStationaryScalarForceOccurrence948.marked_force_exact
