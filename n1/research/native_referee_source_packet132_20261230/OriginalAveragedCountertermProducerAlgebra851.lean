import OriginalAveragedColumnAlgebra851

/-! Original ScheduleProducts(4) producer on a dependent child tree,
with exact averaged Columns(6), actual child cardinal L^4 and actual
parent-of-child inverse as the geometry inputs. The strict physical
geometry supplies these; this file separates algebra from heavy
selected-integral imports. The physical nonlinear N is produced from
the proper-subset source roster, not re-fitted. -/
namespace XuGap.OriginalAveragedColumnAlgebra851
open scoped BigOperators
noncomputable section
variable {𝕜:Type*}[Field 𝕜]
variable (Root:ℕ→Type*)(Child:∀s,Root s→Type*)(childAt:∀s (p:Root s),Child s p→Root (s+1))
  [∀s p,Fintype (Child s p)]
variable (L:ℕ→ℕ)
variable {V E:ℕ→Type*} [∀s,AddCommGroup (V s)][∀s,Module 𝕜 (V s)]
 [∀s,AddCommGroup (E s)][∀s,Module 𝕜 (E s)]
variable (D:∀s,Root s→V s→ₗ[𝕜]E s)
 (P:∀s,Root s→E s→ₗ[𝕜]V s)
 (J:∀s,Root s→V s≃ₗ[𝕜]V s)
 (T:∀s (p:Root s),Child s p→E (s+1)→ₗ[𝕜]E s)
 (N:∀s,Root s→E s)

def actualBackwardQ (s k:ℕ)(p:Root s):E s:=
  match k with
  | 0=>0
  | k+1=>
    let a:=(∑u:Child s p,T s p u (actualBackwardQ (s+1) k (childAt s p u)))+N s p
    a-D s p ((J s p).symm (P s p a))
termination_by k

def actualBackwardA (s k:ℕ)(p:Root s):E s:=
  (∑u:Child s p,T s p u (actualBackwardQ Root Child childAt D P J T N (s+1) k (childAt s p u)))+N s p

def actualBackwardZ (s k:ℕ)(p:Root s):V s:=
  match k with
  | 0=>0
  | k+1=>(J s p).symm (P s p (actualBackwardA Root Child childAt D P J T N s k p))

theorem actualBackwardProjectionZero
    (hproj:∀s p v,P s p (D s p v)=J s p v)
    (s k:ℕ)(p:Root s):
    P s p (actualBackwardQ Root Child childAt D P J T N s k p)=0:=by
  cases k with
  | zero=>simp [actualBackwardQ]
  | succ k=>
      rw [actualBackwardQ]
      simp only [map_sub,hproj,LinearEquiv.apply_symm_apply,sub_self]

theorem actualBackwardQSplit (s k:ℕ)(p:Root s):
    actualBackwardQ Root Child childAt D P J T N s (k+1) p=
      actualBackwardA Root Child childAt D P J T N s k p-D s p (actualBackwardZ Root Child childAt D P J T N s (k+1) p):=by
  rw [actualBackwardQ] ; rfl

variable (M:∀s,Root s→V (s+1)≃ₗ[𝕜]V s) (parent:∀s,Root (s+1)→Root s)

def actualForwardReading (r top k:ℕ)(p:Root (r+k)):V (r+k):=
  match k with
  | 0=>0
  | k+1=>
    let q:=parent (r+k) p
    childReading (L (r+k)) (M (r+k) q)
      (actualForwardReading r top k q)
      (actualBackwardZ Root Child childAt D P J T N (r+k) (top-(r+k)) q)
termination_by k

theorem actualForwardReadingChild (hparent:∀s p (u:Child s p),parent s (childAt s p u)=p) (r top k:ℕ)(p:Root (r+k))
    (u:Child (r+k) p):
    actualForwardReading Root Child childAt L D P J T N M parent r top (k+1) (childAt (r+k) p u)=
      childReading (L (r+k)) (M (r+k) p)
        (actualForwardReading Root Child childAt L D P J T N M parent r top k p)
        (actualBackwardZ Root Child childAt D P J T N (r+k) (top-(r+k)) p):=by
  rw [actualForwardReading,hparent]

def actualProducedG(r top k:ℕ)(p:Root (r+k)):E (r+k):=
  actualBackwardQ Root Child childAt D P J T N (r+k) (top-(r+k)) p+
    D (r+k) p (actualForwardReading Root Child childAt L D P J T N M parent r top k p)

theorem actualProducedTop (r k:ℕ)(p:Root (r+k)):
    actualProducedG Root Child childAt L D P J T N M parent r (r+k) k p=
      D (r+k) p (actualForwardReading Root Child childAt L D P J T N M parent r (r+k) k p):=by
  simp [actualProducedG,actualBackwardQ]

theorem actualProducedReferenceZero
    (hproj:∀s p v,P s p (D s p v)=J s p v)
    (r top:ℕ)(p:Root r):
    P r p (actualProducedG Root Child childAt L D P J T N M parent r top 0 p)=0:=by
  simp [actualProducedG,actualForwardReading,
    actualBackwardProjectionZero Root Child childAt D P J T N hproj]

theorem actualProducedGStep
    (hCard:∀s p,Fintype.card (Child s p)=L s^4)
    (hparent:∀s p (u:Child s p),parent s (childAt s p u)=p)
    (hAverage:∀s p w,((Fintype.card (Child s p):ℕ):𝕜)⁻¹ •
      (∑u:Child s p,T s p u (D (s+1) (childAt s p u) w))=D s p (M s p w))
    (r top k:ℕ)(hk:r+k<top)(p:Root (r+k)):
    actualProducedG Root Child childAt L D P J T N M parent r top k p=
      (∑u:Child (r+k) p,
        T (r+k) p u (actualProducedG Root Child childAt L D P J T N M parent r top (k+1) (childAt (r+k) p u)))+N (r+k) p:=by
  have hf:top-(r+k)=(top-(r+(k+1)))+1:=by
    have h1:1≤top-(r+k):=Nat.one_le_iff_ne_zero.mpr (Nat.sub_ne_zero_of_lt hk)
    calc
      _=(top-(r+k)-1)+1:=(Nat.sub_add_cancel h1).symm
      _=_:=by rw [Nat.sub_sub,Nat.add_assoc]
  have hqs:actualBackwardQ Root Child childAt D P J T N (r+k) (top-(r+k)) p=
      (∑u:Child (r+k) p,
        T (r+k) p u (actualBackwardQ Root Child childAt D P J T N (r+k+1) (top-(r+k+1)) (childAt (r+k) p u)))+
      N (r+k) p-D (r+k) p (actualBackwardZ Root Child childAt D P J T N (r+k) (top-(r+k)) p):=by
    rw [hf,actualBackwardQSplit] ; rfl
  unfold actualProducedG
  rw [hqs]
  simp_rw [actualForwardReadingChild Root Child childAt L D P J T N M parent hparent]
  exact averagedColumnReentry (L (r+k)) (hCard (r+k) p)
    (M (r+k) p) (D (r+k) p) (fun u=>D (r+k+1) (childAt (r+k) p u)) (T (r+k) p) (hAverage (r+k) p)
    (fun u=>actualBackwardQ Root Child childAt D P J T N (r+k+1) (top-(r+k+1)) (childAt (r+k) p u))
    (N (r+k) p) (actualForwardReading Root Child childAt L D P J T N M parent r top k p)
    (actualBackwardZ Root Child childAt D P J T N (r+k) (top-(r+k)) p)

end
end XuGap.OriginalAveragedColumnAlgebra851
#print axioms XuGap.OriginalAveragedColumnAlgebra851.actualBackwardProjectionZero
#print axioms XuGap.OriginalAveragedColumnAlgebra851.actualBackwardQSplit
#print axioms XuGap.OriginalAveragedColumnAlgebra851.actualForwardReadingChild
#print axioms XuGap.OriginalAveragedColumnAlgebra851.actualProducedGStep
#print axioms XuGap.OriginalAveragedColumnAlgebra851.actualProducedTop
#print axioms XuGap.OriginalAveragedColumnAlgebra851.actualProducedReferenceZero
