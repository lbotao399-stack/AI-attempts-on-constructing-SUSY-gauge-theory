import OriginalActualPhysicalChildReentry851
import Mathlib.Tactic

/-! Literal native periodic child-history induction for original
ScheduleProducts(4)-(5), on variable meshes and distinct physical
coefficient spaces at each level. The source N is the already
generated original nonlinear connected increment, not independently
fitted at the next stage. This proves chronological reentry from the
actual top coefficient on the same transported column and counterterm
family. Numerical connected producer N remains a separate source. -/
namespace XuGap.ActualColumnCountertermReentry851
open ActualFiniteSU2OverlapU01 ActualGeneratedSeedGeometry851
open scoped BigOperators
noncomputable section
variable (mesh L:ℕ→ℕ)[∀s,NeZero (mesh s)]
variable {V E:ℕ→Type*} [∀s,AddCommGroup (V s)][∀s,Module ℂ (V s)]
 [∀s,AddCommGroup (E s)][∀s,Module ℂ (E s)]
abbrev ActualChildren (s:ℕ)(p:Site (mesh s)):=
  actualChildFiber (n:=mesh (s+1)) (L s) (toNativeSite p)

variable (D:∀s,Site (mesh s)→V s→ₗ[ℂ]E s)
 (M:∀s,Site (mesh s)→V (s+1)≃ₗ[ℂ]V s)
 (T:∀s (p:Site (mesh s)),ActualChildren mesh L s p→E (s+1)→ₗ[ℂ]E s)
 (Q:∀s,Site (mesh s)→E s)(v z:∀s,Site (mesh s)→V s)
 (N:∀s,Site (mesh s)→E s)

def actualHistoryG (s:ℕ)(p:Site (mesh s)):E s:=Q s p+D s p (v s p)

def actualReturnedFromTop (G:∀s,Site (mesh s)→E s) (s:ℕ) (k:ℕ) (p:Site (mesh s)):E s:=
  match k with
  | 0=>G s p
  | k+1=>(∑u:ActualChildren mesh L s p,
      T s p u (actualReturnedFromTop G (s+1) k u.val))+N s p
termination_by k

theorem actualPhysicalHistoryOneStep
    (hL:∀s,0<L s)(hn:∀s,mesh (s+1)=L s*mesh s)
    (hColumn:∀s p (u:ActualChildren mesh L s p) w,T s p u (D (s+1) u.val w)=D s p (M s p w))
    (hv:∀s p (u:ActualChildren mesh L s p),
      v (s+1) u.val=actualChildReading (L s) (M s p) (v s p) (z s p))
    (hQ:∀s p,Q s p=(∑u:ActualChildren mesh L s p,T s p u (Q (s+1) u.val))+N s p-D s p (z s p))
    (s:ℕ)(p:Site (mesh s)):
    actualHistoryG mesh D Q v s p=
      (∑u:ActualChildren mesh L s p,T s p u (actualHistoryG mesh D Q v (s+1) u.val))+N s p:=by
  unfold actualHistoryG
  rw [hQ]
  simp_rw [hv]
  exact actualPhysicalChildColumnReentry (L s) (hL s) (hn s) (toNativeSite p) (M s p) (D s p)
    (fun u=>D (s+1) u.val) (T s p) (hColumn s p) (fun u=>Q (s+1) u.val)
    (N s p) (v s p) (z s p)

theorem actualPhysicalHistoryReentry
    (hL:∀s,0<L s)(hn:∀s,mesh (s+1)=L s*mesh s)
    (hColumn:∀s p (u:ActualChildren mesh L s p) w,T s p u (D (s+1) u.val w)=D s p (M s p w))
    (hv:∀s p (u:ActualChildren mesh L s p),
      v (s+1) u.val=actualChildReading (L s) (M s p) (v s p) (z s p))
    (hQ:∀s p,Q s p=(∑u:ActualChildren mesh L s p,T s p u (Q (s+1) u.val))+N s p-D s p (z s p))
    (k s:ℕ)(p:Site (mesh s)):
    actualReturnedFromTop mesh L T N (actualHistoryG mesh D Q v) s k p=
      actualHistoryG mesh D Q v s p:=by
  induction k generalizing s with
  | zero=>rw [actualReturnedFromTop]
  | succ k ih=>
      rw [actualReturnedFromTop]
      simp_rw [ih]
      exact (actualPhysicalHistoryOneStep mesh L D M T Q v z N hL hn hColumn hv hQ s p).symm
end
end XuGap.ActualColumnCountertermReentry851
#print axioms XuGap.ActualColumnCountertermReentry851.actualPhysicalHistoryOneStep
#print axioms XuGap.ActualColumnCountertermReentry851.actualPhysicalHistoryReentry
