import ActualOldSignedAliasMomentum432

/-! Literal ordinary scalar filter and Laplacian signed covariance.
The centered box factors use the actual reversed digit, not a different
block kernel, and both line factors retain their physical orientations. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix

theorem actualOldHistDeltaSigned432 (σ:HistSignedCoord)(p:HistMomentum):
    histDelta (histSignedMomentum σ p)=histDelta p:=by
  unfold histDelta
  rw [←Equiv.sum_comp σ.1 (fun i=>histQ (histSignedMomentum σ p) i*histQstar (histSignedMomentum σ p) i)]
  apply Finset.sum_congr rfl
  intro i _
  simp only [histQstar,histQ,histSignedMomentum,Equiv.symm_apply_apply,Pi.neg_apply,histAxisSign]
  by_cases h:σ.2 i <;> simp [h] <;> ring

def actualOldOneBox432 (L:ℕ)(x:ℂ):ℂ:=
  (∑j:Fin L,Complex.exp (Complex.I*((j.val:ℂ)-(((L-1)/2:ℕ):ℂ))*x))/(L:ℂ)

theorem actualOldOneBoxNeg432 (L:ℕ)(hodd:L%2=1)(x:ℂ):
    actualOldOneBox432 L (-x)=actualOldOneBox432 L x:=by
  unfold actualOldOneBox432
  congr 1
  let E:Equiv.Perm (Fin L):=⟨Fin.rev,Fin.rev,Fin.rev_rev,Fin.rev_rev⟩
  rw [←Equiv.sum_comp E
    (fun j:Fin L=>Complex.exp (Complex.I*((j.val:ℂ)-(((L-1)/2:ℕ):ℂ))*(-x)))]
  apply Finset.sum_congr rfl
  intro j _
  change Complex.exp (Complex.I*(((j.rev).val:ℂ)-(((L-1)/2:ℕ):ℂ))*(-x))=_
  have hc:(((j.rev).val:ℂ)-(((L-1)/2:ℕ):ℂ))= -((j.val:ℂ)-(((L-1)/2:ℕ):ℂ)):=by
    rw [Fin.val_rev]
    have hh:((L-(j.val+1):ℕ):ℤ)-(((L-1)/2:ℕ):ℤ)= -((j.val:ℤ)-(((L-1)/2:ℕ):ℤ)):=by have h:=j.isLt;omega
    exact_mod_cast hh
  rw [hc]
  congr 1
  ring

theorem actualOldHistBoxSigned432 (L:ℕ)(hodd:L%2=1)(σ:HistSignedCoord)(p:HistMomentum):
    histBox L (histSignedMomentum σ p)=histBox L p:=by
  change (∏i:Fin 4,actualOldOneBox432 L (histSignedMomentum σ p i))=∏i:Fin 4,actualOldOneBox432 L (p i)
  rw [←Equiv.prod_comp σ.1 (fun i=>actualOldOneBox432 L (histSignedMomentum σ p i))]
  apply Finset.prod_congr rfl
  intro i _
  simp only [histSignedMomentum,Equiv.symm_apply_apply,histAxisSign]
  by_cases h:σ.2 i
  · simp only [h,if_true,neg_mul,one_mul]
    exact actualOldOneBoxNeg432 L hodd (p i)
  · simp [h]

theorem actualOldHistLinePairSigned432 (L:ℕ)(σ:HistSignedCoord)(p:HistMomentum)(i:Fin 4):
    histLine L (histSignedMomentum σ p) (σ.1 i)*histLine L (-histSignedMomentum σ p) (σ.1 i)=
      histLine L p i*histLine L (-p) i:=by
  unfold histLine
  simp only [histSignedMomentum,Equiv.symm_apply_apply,histAxisSign,Pi.neg_apply]
  by_cases h:σ.2 i <;> simp [h] <;> ring

theorem actualOldHistFilterPairSigned432 (L J:ℕ)(hodd:L%2=1)(σ:HistSignedCoord)(p:HistMomentum)(i:Fin 4):
    histFilter L J (histSignedMomentum σ p) (σ.1 i)*histFilterStar L J (histSignedMomentum σ p) (σ.1 i)=
      histFilter L J p i*histFilterStar L J p i:=by
  unfold histFilterStar histFilter
  rw [←actualHistSignedMomentumNeg432,actualOldHistBoxSigned432 L hodd,actualOldHistBoxSigned432 L hodd]
  have h:=actualOldHistLinePairSigned432 L σ p i
  rw [←actualHistSignedMomentumNeg432] at h
  calc
    _=histBox L p^J*histBox L (-p)^J*
       (histLine L (histSignedMomentum σ p) (σ.1 i)*histLine L (histSignedMomentum σ (-p)) (σ.1 i)):=by ring
    _=_:=by rw [h];ring

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldHistDeltaSigned432
#print axioms Step17Source.Occupied.HardTwo.actualOldHistFilterPairSigned432
