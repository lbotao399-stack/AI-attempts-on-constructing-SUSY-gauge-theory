import XuGap.OriginalShortOrderedWick851
import XuGap.OriginalShortProjectedScalar851
import Mathlib.LinearAlgebra.Span.Basic
namespace XuGap.NativeSchwartz
noncomputable section
open scoped InnerProductSpace
variable {F V:Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [AddCommGroup V] [Module ℂ V]
 (create:F→ₗ[ℂ](V→ₗ[ℂ]V)) (remove:F→(V→ₗ[ℂ]V))
 (cc:∀ x y w,create x (create y w)+create y (create x w)=0)
 (csq:∀ x w,create x (create x w)=0)
 (cr:∀ x y w,create x (remove y w)+remove y (create x w)=⟪y,x⟫_ℂ • w)
 (vac:V)
include cc csq in
/-- Actual occupied wedge is a product of the actual original ordered
creation columns of the displaced occupied subspace. Creation in any
listed occupied column kills it by the exact exterior CAR. -/
theorem originalShortOccupiedBasisKill851 (L:List F)(x:F)(hx:x∈L):
    create x (originalShortWordAct851 create L vac)=0:=by
  induction L with
  | nil=>simp at hx
  | cons a L ih=>
    rcases List.mem_cons.mp hx with he|he
    · subst a;exact csq _ _
    · rw [originalShortWordAct_cons851]
      have h:=cc x a (originalShortWordAct851 create L vac)
      rw [ih he,map_zero,add_zero] at h
      exact h
include cc csq in
/-- Any actual linear combination in the occupied subspace kills the
same ordered displaced wedge, with no assumption that it lies in P. -/
theorem originalShortOccupiedSpanKill851 (L:List F)(x:F)(hx:x∈Submodule.span ℂ {z:F|z∈L}):
    create x (originalShortWordAct851 create L vac)=0:=by
  classical
  refine Submodule.span_induction (p:=fun x _=>create x (originalShortWordAct851 create L vac)=0) ?_ ?_ ?_ ?_ hx
  · intro y hy
    exact originalShortOccupiedBasisKill851 create cc csq vac L y hy
  · simp
  · intro y z hy hz h1 h2
    simp [map_add,h1,h2]
  · intro c y hy h1
    simp [map_smul,h1]
include cr in
/-- Removal at an actual covector orthogonal to all occupied columns
kills the same wedge. The actual raw vacuum removal is zero. -/
theorem originalShortOccupiedRemoveKill851 (L:List F)(y:F)(h0:remove y vac=0)
    (hOrth:∀ x∈L,⟪y,x⟫_ℂ=0):remove y (originalShortWordAct851 create L vac)=0:=by
  induction L with
  | nil=>exact h0
  | cons a L ih=>
    rw [originalShortWordAct_cons851]
    have h:=cr a y (originalShortWordAct851 create L vac)
    rw [ih (fun x hx=>hOrth x (List.mem_cons_of_mem a hx)),map_zero,zero_add,
      hOrth a List.mem_cons_self,zero_smul] at h
    exact h
variable (M Mstar:F→ₗ[ℂ]F)
 (hM2:∀ x,M (M x)=M x)
 (hMstar:∀ x y,⟪Mstar x,y⟫_ℂ=⟪x,M y⟫_ℂ)
 (L:List F)(hRange:∀ x,M x∈Submodule.span ℂ {z:F|z∈L})
 (hOcc:∀ x∈L,M x=x)
 (hVac:∀ y,remove y vac=0)
include cc csq hRange in
/-- Actual M range is the original displaced occupied subspace; this
supplies the killing creation hypothesis of the ordered Wick theorem. -/
theorem originalShortActualCreationKill851 (x:F):create (M x) (originalShortWordAct851 create L vac)=0:=by
  exact originalShortOccupiedSpanKill851 create cc csq vac L (M x) (hRange x)
include cr hMstar hOcc hVac in
/-- The actual complementary removal argument y−M†y annihilates the
displaced wedge, since M is identity on its actual occupied range. -/
theorem originalShortActualRemovalKill851 (y:F):remove (y-Mstar y) (originalShortWordAct851 create L vac)=0:=by
  apply originalShortOccupiedRemoveKill851 create remove cr vac L _ (hVac _)
  intro x hx
  rw [inner_sub_left,hMstar,hOcc x hx,sub_self]
#print axioms originalShortOccupiedBasisKill851
#print axioms originalShortOccupiedSpanKill851
#print axioms originalShortOccupiedRemoveKill851
#print axioms originalShortActualCreationKill851
#print axioms originalShortActualRemovalKill851
end
end XuGap.NativeSchwartz
