import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.Abel

/-! Algebraic primitive of ORIGINAL Columns(6), with its actual averaged
child transport. The physical child cardinal for this application is
strict actual geometry in OriginalActualPhysicalChildReentry851.
Separated here to replay the average correction without reimporting
the large physical source chain. No per-child identity is assumed. -/
namespace XuGap.OriginalAveragedColumnAlgebra851
open scoped BigOperators
noncomputable section
variable {𝕜 U V V' E E':Type*}[Field 𝕜][Fintype U]
 [AddCommGroup V][Module 𝕜 V] [AddCommGroup V'][Module 𝕜 V']
 [AddCommGroup E][Module 𝕜 E] [AddCommGroup E'][Module 𝕜 E']

def childReading (L:ℕ)(M:V'≃ₗ[𝕜]V)(v z:V):V':=
  ((L^4:ℕ):𝕜)⁻¹ • M.symm (v-z)

theorem averagedColumnTransport
    (L:ℕ)(hCard:Fintype.card U=L^4)(M:V'≃ₗ[𝕜]V)(D:V→ₗ[𝕜]E)
    (Dchild:U→V'→ₗ[𝕜]E')(Tchild:U→E'→ₗ[𝕜]E)
    (hAverage:∀w,((Fintype.card U:ℕ):𝕜)⁻¹ • (∑u,Tchild u (Dchild u w))=D (M w))
    (v z:V):
    (∑u,Tchild u (Dchild u (childReading L M v z)))=D (v-z):=by
  simp_rw [childReading,map_smul]
  rw [←Finset.smul_sum,←hCard,hAverage,LinearEquiv.apply_symm_apply]

theorem averagedColumnReentry
    (L:ℕ)(hCard:Fintype.card U=L^4)(M:V'≃ₗ[𝕜]V)(D:V→ₗ[𝕜]E)
    (Dchild:U→V'→ₗ[𝕜]E')(Tchild:U→E'→ₗ[𝕜]E)
    (hAverage:∀w,((Fintype.card U:ℕ):𝕜)⁻¹ • (∑u,Tchild u (Dchild u w))=D (M w))
    (Qchild:U→E')(N:E)(v z:V):
    let A:=(∑u,Tchild u (Qchild u))+N
    let Q:=A-D z
    Q+D v=(∑u,Tchild u (Qchild u+Dchild u (childReading L M v z)))+N:=by
  dsimp
  simp_rw [map_add]
  rw [Finset.sum_add_distrib,averagedColumnTransport L hCard M D Dchild Tchild hAverage,map_sub]
  abel

end

noncomputable section
variable {𝕜:Type*}[Field 𝕜]
variable (Root:ℕ→Type*)(Child:∀s,Root s→Type*)(parentChild:∀s (p:Root s),Child s p→Root (s+1))
 [∀s p,Fintype (Child s p)]
variable (L:ℕ→ℕ)
variable {V E:ℕ→Type*}[∀s,AddCommGroup (V s)][∀s,Module 𝕜 (V s)]
 [∀s,AddCommGroup (E s)][∀s,Module 𝕜 (E s)]
variable (D:∀s,Root s→V s→ₗ[𝕜]E s)
 (M:∀s,Root s→V (s+1)≃ₗ[𝕜]V s)
 (T:∀s (p:Root s),Child s p→E (s+1)→ₗ[𝕜]E s)
 (Q:∀s,Root s→E s)(v z:∀s,Root s→V s)
 (N:∀s,Root s→E s)

def historyG(s:ℕ)(p:Root s):E s:=Q s p+D s p (v s p)

def returnedFromTop (G:∀s,Root s→E s)(s k:ℕ)(p:Root s):E s:=
  match k with
  | 0=>G s p
  | k+1=>(∑u:Child s p,T s p u (returnedFromTop G (s+1) k (parentChild s p u)))+N s p
termination_by k

theorem averagedHistoryStep
    (hCard:∀s p,Fintype.card (Child s p)=L s^4)
    (hAverage:∀s p w,((Fintype.card (Child s p):ℕ):𝕜)⁻¹ •
      (∑u:Child s p,T s p u (D (s+1) (parentChild s p u) w))=D s p (M s p w))
    (hv:∀s p (u:Child s p),v (s+1) (parentChild s p u)=
      childReading (L s) (M s p) (v s p) (z s p))
    (hQ:∀s p,Q s p=(∑u:Child s p,T s p u (Q (s+1) (parentChild s p u)))+N s p-D s p (z s p))
    (s:ℕ)(p:Root s):
    historyG Root D Q v s p=
      (∑u:Child s p,T s p u (historyG Root D Q v (s+1) (parentChild s p u)))+N s p:=by
  unfold historyG
  rw [hQ]
  simp_rw [hv]
  exact averagedColumnReentry (L s) (hCard s p) (M s p) (D s p)
    (fun u=>D (s+1) (parentChild s p u)) (T s p) (hAverage s p)
    (fun u=>Q (s+1) (parentChild s p u)) (N s p) (v s p) (z s p)

theorem averagedHistoryReentry
    (hCard:∀s p,Fintype.card (Child s p)=L s^4)
    (hAverage:∀s p w,((Fintype.card (Child s p):ℕ):𝕜)⁻¹ •
      (∑u:Child s p,T s p u (D (s+1) (parentChild s p u) w))=D s p (M s p w))
    (hv:∀s p (u:Child s p),v (s+1) (parentChild s p u)=
      childReading (L s) (M s p) (v s p) (z s p))
    (hQ:∀s p,Q s p=(∑u:Child s p,T s p u (Q (s+1) (parentChild s p u)))+N s p-D s p (z s p))
    (k s:ℕ)(p:Root s):
    returnedFromTop Root Child parentChild T N (historyG Root D Q v) s k p=historyG Root D Q v s p:=by
  induction k generalizing s with
  | zero=>rw [returnedFromTop]
  | succ k ih=>
      rw [returnedFromTop]
      simp_rw [ih]
      exact (averagedHistoryStep Root Child parentChild L D M T Q v z N hCard hAverage hv hQ s p).symm
end
end XuGap.OriginalAveragedColumnAlgebra851
#print axioms XuGap.OriginalAveragedColumnAlgebra851.averagedColumnTransport
#print axioms XuGap.OriginalAveragedColumnAlgebra851.averagedColumnReentry
#print axioms XuGap.OriginalAveragedColumnAlgebra851.averagedHistoryStep
#print axioms XuGap.OriginalAveragedColumnAlgebra851.averagedHistoryReentry
