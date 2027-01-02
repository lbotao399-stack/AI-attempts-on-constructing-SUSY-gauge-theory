import OriginalActualThreeListOpenPairPaths851
import OriginalActualThreeListPhysicalPaths851
import Mathlib.Tactic
namespace Step17Source.Occupied.Marked
open OriginalActualCompletePathMatrix948 OriginalActualThreeListPhysicalPaths851 OriginalActualThreeListOpenPairPaths851 OriginalActualThreeListArgumentMatrices948 Matrix
open scoped BigOperators Matrix
noncomputable section
variable {f c:Type}[Fintype f][DecidableEq f][Fintype c]

theorem rawP3OpenParticle432 (Pp J Pc Pm P:PathMatrix f f)(Ep:PathMatrix c f)(Eh:PathMatrix f c)(i:f)(j:c):
 signed (actualOpenPath Pp J Pc Pm P Ep Eh) (.inl i) (.inl j) = ((signed Ep)*((signed Pp)*(signed J))ᵀ)ᵀ i j := by
 simp only [actualOpenPath,colPath_signed,signed_transposePath,signed_mulPath,Matrix.fromCols_apply_inl,Matrix.transpose_apply,Matrix.mul_apply,actualCreationPath,colPath_signed]

theorem rawP3OpenHole432 (Pp J Pc Pm P:PathMatrix f f)(Ep:PathMatrix c f)(Eh:PathMatrix f c)(i:f)(j:c):
 signed (actualOpenPath Pp J Pc Pm P Ep Eh) (.inl i) (.inr j) = ((signed Pm)*(signed Eh)) i j := by
 simp only [actualOpenPath,colPath_signed,signed_transposePath,signed_mulPath,Matrix.fromCols_apply_inr,Matrix.mul_apply,actualRemovalPath,rowPath_signed,Matrix.fromRows_apply_inl]

theorem rawP3RemovalPrice432 (Pm P:PathMatrix f f)(i j:f):
 absPrice (actualRemovalPath Pm P) (.inl i) j=absPrice Pm i j := by
 simp only [actualRemovalPath,rowPath,absPrice_transposePath,colPath_price,Matrix.transpose_apply,Matrix.fromCols_apply_inl]

theorem rawP3CreationPrice432 (Pp J Pc:PathMatrix f f)(i j:f):
 absPrice (actualCreationPath Pp J Pc) j (.inl i)=(absPrice Pp*absPrice J) i j := by
 simp only [actualCreationPath,colPath_price,absPrice_transposePath,absPrice_mulPath,Matrix.fromCols_apply_inl,Matrix.transpose_apply]

theorem rawP3OrderedPairPriceZero432 (Pp J Pc Pm P M Mc:PathMatrix f f)(i j:f)
 (h: (∀a,absPrice Pm i a=0 ∧ absPrice Pm j a=0) ∨ (∀a,(absPrice Pp*absPrice J) i a=0 ∧ (absPrice Pp*absPrice J) j a=0)):
 absPrice (actualContinuedPairPath Pp J Pc Pm P M Mc) (.inl i) (.inl j)=0 := by
 let Y:=actualRemovalPath Pm P
 let X:=actualCreationPath Pp J Pc
 have hz (K:PathMatrix f f)(a b:f)(ha:a=i ∨ a=j)(hb:b=i ∨ b=j):
   absPrice (mulPath (mulPath Y K) X) (.inl a) (.inl b)=0 := by
   rw [absPrice_mulPath,absPrice_mulPath]
   rcases h with h | h
   · have hy(t:f):absPrice Y (.inl a) t=0:=by
       rw [show absPrice Y (.inl a) t=absPrice Pm a t from rawP3RemovalPrice432 Pm P a t]
       rcases ha with rfl | rfl
       · exact (h t).1
       · exact (h t).2
     simp [Matrix.mul_apply,hy]
   · have hx(t:f):absPrice X t (.inl b)=0:=by
       rw [show absPrice X t (.inl b)=(absPrice Pp*absPrice J) b t from rawP3CreationPrice432 Pp J Pc b t]
       rcases hb with rfl | rfl
       · exact (h t).1
       · exact (h t).2
     simp [Matrix.mul_apply,hx]
 have ho (a b:f)(ha:a=i ∨ a=j)(hb:b=i ∨ b=j):absPrice (orderedPath Y M Mc X) (.inl a) (.inl b)=0:=by
   simp only [orderedPath,absPrice_addPath,absPrice_transposePath,Matrix.add_apply,Matrix.transpose_apply]
   rw [hz M b a hb ha,hz Mc a b ha hb,add_zero]
 unfold actualContinuedPairPath
 change absPrice (continuedPath actualSide (orderedPath Y M Mc X)) (.inl i) (.inl j)=0
 apply le_antisymm _ (absPrice_nonneg _ _ _)
 exact (continuedPath_price_le actualSide (orderedPath Y M Mc X) (.inl i) (.inl j)).trans (by rw [ho i j (Or.inl rfl) (Or.inr rfl),ho j i (Or.inr rfl) (Or.inl rfl),add_zero])
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawP3OpenParticle432
#print axioms Step17Source.Occupied.Marked.rawP3OpenHole432
#print axioms Step17Source.Occupied.Marked.rawP3RemovalPrice432
#print axioms Step17Source.Occupied.Marked.rawP3CreationPrice432
#print axioms Step17Source.Occupied.Marked.rawP3OrderedPairPriceZero432
