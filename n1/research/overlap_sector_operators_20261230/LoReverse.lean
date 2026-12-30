import LoStable
import LoClaim

/-!
# The converse uses maximality on the full space of invariant vectors
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner
namespace LorentzCorner
variable {T : Theory}

theorem central_block (s : Seed T) (a : Graded T) (h : Central T) (A : SL2) :
    Corner T (block T A) := by
  refine (maximal s a _).mpr ⟨supported T A,?_⟩
  intro z k
  obtain ⟨B,⟨p,_⟩,_⟩ := isometry s z k
  ext v
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,block_eval,block_eval,
    self (k.1 v)]
  have e := h _ p.1 0 A (proj T v)
  rw [Move.trans_zero,Move.trans_zero,p.2 _ (stable (fixed_proj v) A),p.2 _ (fixed_proj v),
    trim k] at e
  exact e.symm

theorem abelian_action (s : Seed T) (a : Graded T) (h : Central T)
    {v : T.H} (p : Fixed T v) (A B : SL2) :
    T.U.lor (A*B) v = T.U.lor (B*A) v := by
  have e := (maximal s a _).mp (central_block s a h A) |>.2 _ (central_block s a h B)
  have r := DFunLike.congr_fun e v
  simp only [ContinuousLinearMap.comp_apply,block_eval,self p,self (stable p A),
    self (stable p B)] at r
  rw [map_mul,map_mul]
  exact r

#print axioms LorentzCorner.central_block
#print axioms LorentzCorner.abelian_action
end LorentzCorner
