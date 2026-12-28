import XuGap.ActualCompactWardCatalogue
noncomputable section
open Set
namespace XuGap
variable {H ι:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 {R:UnitResolution H} (F:ContinuumFields R ι)
/-- Original Operators(8), in the common all-homogeneous-field label indexing of Sectors 3.
The target label includes the normalized linear combination of field vectors if a spin frame
is changed, since the original field catalogue includes every vector of either parity. -/
structure ActualOperators8Labels where
  qLabel : Fin 2→ι→ι
  barLabel : Fin 2→ι→ι
  qParity : ∀ a i,F.parity (qLabel a i)= !F.parity i
  barParity : ∀ a i,F.parity (barLabel a i)= !F.parity i
  qIdentity : ∀ a i (f:SpaceTest),HasCompactSupport (⇑f:Momentum→ℂ)→
    gradedDiff (F.susy.Q a) (F.smear i f).act (F.parity i)=(F.smear (qLabel a i) f).act
  barIdentity : ∀ a i (f:SpaceTest),HasCompactSupport (⇑f:Momentum→ℂ)→
    gradedDiff (F.susy.bar a) (F.smear i f).act (F.parity i)=(F.smear (barLabel a i) f).act
def actualCatalogue_operators8 (K:ActualOperators8Labels F):ActualCompactWardCatalogue F where
  q a i:=Finsupp.single (K.qLabel a i) 1
  bar a i:=Finsupp.single (K.barLabel a i) 1
  qParity a i j hj:=by
    have h:j=K.qLabel a i:=Finset.mem_singleton.mp (Finsupp.support_single_subset hj)
    rw [h,K.qParity]
  barParity a i j hj:=by
    have h:j=K.barLabel a i:=Finset.mem_singleton.mp (Finsupp.support_single_subset hj)
    rw [h,K.barParity]
  qRead a i f hf:=by rw [Finsupp.sum_single_index (by simp),one_smul,K.qIdentity a i f hf]
  barRead a i f hf:=by rw [Finsupp.sum_single_index (by simp),one_smul,K.barIdentity a i f hf]
#print axioms XuGap.actualCatalogue_operators8
end XuGap
