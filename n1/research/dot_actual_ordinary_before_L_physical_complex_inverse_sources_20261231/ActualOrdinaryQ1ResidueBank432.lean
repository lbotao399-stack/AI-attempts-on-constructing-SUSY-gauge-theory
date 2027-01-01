import ActualOrdinaryBareQRelativeAssembly432
import ActualOrdinaryPhysicalX0MeanMultiplicity432

/-! Actual one centered straight connector: positive residue
occurrence bank of every ordered J-fold sample and every one of
L true forward stored links. Counting-only N=L, no new measure.
This gives the actual L^-1 Schur norm and relative complex
variation without differentiating a cancellation estimate. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators Matrix

abbrev ActualQ1ResidueKey432 (step:ActualOrdinaryHistoryStep):Type:=
  Fin 4×ActualFirstVariableOffsetChoice step.L step.J×Fin step.L

def actualQ1LiftedStoredOffset432 (step:ActualOrdinaryHistoryStep)
    (j:ActualQ1ResidueKey432 step):LiftVector:=
  actualFirstVariableOffset step.L step.J j.2.1+Pi.single j.1 (j.2.2.val:ℤ)

def actualQ1ResidueSource432 (step:ActualOrdinaryHistoryStep)(j:ActualQ1ResidueKey432 step):Fin 4:=j.1

def actualQ1ResidueTarget432 (step:ActualOrdinaryHistoryStep)(j:ActualQ1ResidueKey432 step):
    Paper.Lattice (actualOrdinaryResiduePeriod432 step)×Fin 4:=
  (fun i=>((actualQ1LiftedStoredOffset432 step j i+(((step.L-1)/2:ℕ):ℤ):ℤ):ZMod step.L),j.1)

def actualQ1ResiduePhase432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (j:ActualQ1ResidueKey432 step):ℂ:=
  Complex.exp (Complex.I*∑i:Fin 4,p i*(actualQ1LiftedStoredOffset432 step j i:ℂ)/(step.L:ℂ))

def actualQ1ResidueWeight432 (step:ActualOrdinaryHistoryStep):ℝ:=1/(step.L:ℝ)^(4*step.J)

def actualQ1ResidueMatrix432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum):
    Matrix (Fin 4) (Paper.Lattice (actualOrdinaryResiduePeriod432 step)×Fin 4) ℂ:=
  actualPhysicalOccurrenceMatrix432 (actualQ1ResidueSource432 step) (actualQ1ResidueTarget432 step)
    (actualQ1ResiduePhase432 step p) (actualQ1ResidueWeight432 step)

def actualQ1ResidueMajorant432 (step:ActualOrdinaryHistoryStep):
    Matrix (Fin 4) (Paper.Lattice (actualOrdinaryResiduePeriod432 step)×Fin 4) ℝ:=
  actualPhysicalOccurrenceMajorant432 (actualQ1ResidueSource432 step) (actualQ1ResidueTarget432 step)
    (actualQ1ResidueWeight432 step)

def actualQ1SourceFiberEquiv432 (step:ActualOrdinaryHistoryStep)(i:Fin 4):
    {j:ActualQ1ResidueKey432 step//actualQ1ResidueSource432 step j=i}≃
      ActualFirstVariableOffsetChoice step.L step.J×Fin step.L where
  toFun j:=j.val.2
  invFun j:=⟨(i,j),rfl⟩
  left_inv j:=by rcases j with ⟨⟨i',j⟩,h⟩; subst i'; rfl
  right_inv j:=rfl

theorem actualQ1ResidueRowMass432 (step:ActualOrdinaryHistoryStep)(i:Fin 4):
    (∑e:Paper.Lattice (actualOrdinaryResiduePeriod432 step)×Fin 4,
      actualQ1ResidueMajorant432 step i e)=(step.L:ℝ):=by
  unfold actualQ1ResidueMajorant432
  rw [actualPhysicalOccurrenceRowMass432,Fintype.card_congr (actualQ1SourceFiberEquiv432 step i)]
  simp only [Fintype.card_prod,Fintype.card_fin]
  have hcard:Fintype.card (ActualFirstVariableOffsetChoice step.L step.J)=step.L^(4*step.J):=by
    simp [ActualFirstVariableOffsetChoice,HistAlias,Fintype.card_fun,pow_mul]
  rw [hcard]
  unfold actualQ1ResidueWeight432
  push_cast
  have hL:(step.L:ℝ)≠0:=by exact_mod_cast step.hL.ne'
  field_simp [hL] <;> ring

def actualQ1TargetRequiredOffset432 (step:ActualOrdinaryHistoryStep)
    (e:Paper.Lattice (actualOrdinaryResiduePeriod432 step)×Fin 4)(r:Fin step.L):
    Fin 4→ZMod step.L:=
  fun i=>e.1 i-(((step.L-1)/2:ℕ):ZMod step.L)-
    ((Pi.single e.2 (r.val:ℤ) i:ℤ):ZMod step.L)

def actualQ1TargetFiberEquiv432 (step:ActualOrdinaryHistoryStep)(m:ℕ)
    (hJ:step.J=m+1)(e:Paper.Lattice (actualOrdinaryResiduePeriod432 step)×Fin 4)
    [NeZero step.L]:
    {j:ActualQ1ResidueKey432 step//actualQ1ResidueTarget432 step j=e}≃
      Σ r:Fin step.L,actualFirstVariableResidueFiber step.L m (actualQ1TargetRequiredOffset432 step e r):=by
  rcases step with ⟨L,hL,J,κ⟩
  dsimp at hJ
  subst J
  let step:ActualOrdinaryHistoryStep:=⟨L,hL,m+1,κ⟩
  change {j:ActualQ1ResidueKey432 step//actualQ1ResidueTarget432 step j=e}≃
      Σ r:Fin step.L,actualFirstVariableResidueFiber step.L m (actualQ1TargetRequiredOffset432 step e r)
  refine {
    toFun:=?_,invFun:=?_,left_inv:=?_,right_inv:=?_ }
  · rintro ⟨⟨i,d,r⟩,he⟩
    have hi:i=e.2:=congrArg Prod.snd he
    subst i
    refine ⟨r,⟨d,?_⟩⟩
    intro j
    have hh:=congrFun (congrArg Prod.fst he) j
    unfold actualQ1ResidueTarget432 actualQ1LiftedStoredOffset432 at hh
    unfold actualQ1TargetRequiredOffset432 actualFirstVariableResidue
    simp [Pi.add_apply,Int.cast_add] at hh ⊢
    linear_combination hh
  · rintro ⟨r,⟨d,hd⟩⟩
    refine ⟨(e.2,d,r),?_⟩
    apply Prod.ext
    · funext j
      have hh:=hd j
      unfold actualQ1ResidueTarget432 actualQ1LiftedStoredOffset432
      unfold actualQ1TargetRequiredOffset432 actualFirstVariableResidue at hh
      simp [Pi.add_apply,Int.cast_add] at hh ⊢
      linear_combination hh
    · rfl
  · rintro ⟨⟨i,d,r⟩,he⟩
    have hi:i=e.2:=congrArg Prod.snd he
    subst i
    rfl
  · rintro ⟨r,⟨d,hd⟩⟩
    rfl

theorem actualQ1ResidueColumnMass432 (step:ActualOrdinaryHistoryStep)(hJ:0<step.J)
    (e:Paper.Lattice (actualOrdinaryResiduePeriod432 step)×Fin 4):
    (∑i:Fin 4,actualQ1ResidueMajorant432 step i e)=1/(step.L:ℝ)^3:=by
  letI:NeZero step.L:=⟨step.hL.ne'⟩
  let m:=step.J-1
  have hj:step.J=m+1:=by omega
  unfold actualQ1ResidueMajorant432
  rw [actualPhysicalOccurrenceColMass432,Fintype.card_congr (actualQ1TargetFiberEquiv432 step m hj e)]
  rw [Fintype.card_sigma]
  simp_rw [actualFirstVariableResidueCard]
  simp only [Finset.sum_const,Fintype.card_fin,nsmul_eq_mul]
  unfold actualQ1ResidueWeight432
  push_cast
  have hL:(step.L:ℝ)≠0:=by exact_mod_cast step.hL.ne'
  rw [show 4*step.J=4*m+4 by omega,pow_add]
  field_simp [hL] <;> ring

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualQ1ResidueColumnMass432
