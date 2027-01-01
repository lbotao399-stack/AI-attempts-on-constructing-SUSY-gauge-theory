import ActualPhysicalOccurrenceSchurBank432

/-! Actual first/mean positive and signed occurrence matrix banks
for chosen stationary rectangle. The finite index is the true
ordered physical pair label and axial stored occurrence. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix
variable {N M:ℕ+}

abbrev ActualX0FirstBankKey432 (step:ActualOrdinaryHistoryStep):Type:=
  Σ i:Fin 4,ActualX0FirstPath432 (N:=N) step i
abbrev ActualX0MeanBankKey432 (step:ActualOrdinaryHistoryStep):Type:=
  Σ i:Fin 4,ActualX0MeanPath432 (N:=N) step i

def actualX0FirstBankSource432 (step:ActualOrdinaryHistoryStep)
    (q:ActualX0FirstBankKey432 (N:=N) step):Paper.Lattice N:=q.2.1

def actualX0FirstBankTarget432 (step:ActualOrdinaryHistoryStep)
    (q:ActualX0FirstBankKey432 (N:=N) step):Paper.Lattice N×Fin 4:=
  (actualX0FirstStoredPhysicalPoint432 (M:=M) step q.1 q.2,q.1)

def actualX0FirstBankSign432 (step:ActualOrdinaryHistoryStep)
    (q:ActualX0FirstBankKey432 (N:=N) step):ℂ:=
  actualRectAxisSign432 (ActualStationarySide432 step)
    (actualOrdinaryStationaryRectangleCentralMember432 step q.2.1) q.2.2.1 q.1

def actualX0MeanBankSource432 (step:ActualOrdinaryHistoryStep)
    (q:ActualX0MeanBankKey432 (N:=N) step):Paper.Lattice N:=q.2.1

def actualX0MeanBankTarget432 (step:ActualOrdinaryHistoryStep)
    (q:ActualX0MeanBankKey432 (N:=N) step):Paper.Lattice N×Fin 4:=
  (actualX0MeanStoredPhysicalPoint432 (M:=M) step q.1 q.2,q.1)

def actualX0MeanBankSign432 (step:ActualOrdinaryHistoryStep)
    (q:ActualX0MeanBankKey432 (N:=N) step):ℂ:=
  actualRectAxisSign432 (ActualStationarySide432 step)
    (actualStationarySampleMember432 step q.2.2.1) q.2.2.2.1 q.1

def actualX0FirstBankWeight432 (step:ActualOrdinaryHistoryStep):ℝ:=
  1/((ActualStationarySide432 step:ℝ)^4*24)

def actualX0MeanBankWeight432 (step:ActualOrdinaryHistoryStep):ℝ:=
  1/((ActualStationarySide432 step:ℝ)^4*24*(step.L:ℝ)^(4*step.J))

def actualX0FirstOccurrenceMatrix432 (step:ActualOrdinaryHistoryStep):Matrix
    (Paper.Lattice N) (Paper.Lattice N×Fin 4) ℂ:=
  actualPhysicalOccurrenceMatrix432 (actualX0FirstBankSource432 step)
    (actualX0FirstBankTarget432 (M:=M) step) (actualX0FirstBankSign432 step) (actualX0FirstBankWeight432 step)

def actualX0MeanOccurrenceMatrix432 (step:ActualOrdinaryHistoryStep):Matrix
    (Paper.Lattice N) (Paper.Lattice N×Fin 4) ℂ:=
  actualPhysicalOccurrenceMatrix432 (actualX0MeanBankSource432 step)
    (actualX0MeanBankTarget432 (M:=M) step) (actualX0MeanBankSign432 step) (actualX0MeanBankWeight432 step)

def actualX0FirstOccurrenceMajorant432 (step:ActualOrdinaryHistoryStep):Matrix
    (Paper.Lattice N) (Paper.Lattice N×Fin 4) ℝ:=
  actualPhysicalOccurrenceMajorant432 (actualX0FirstBankSource432 step)
    (actualX0FirstBankTarget432 (M:=M) step) (actualX0FirstBankWeight432 step)

def actualX0MeanOccurrenceMajorant432 (step:ActualOrdinaryHistoryStep):Matrix
    (Paper.Lattice N) (Paper.Lattice N×Fin 4) ℝ:=
  actualPhysicalOccurrenceMajorant432 (actualX0MeanBankSource432 step)
    (actualX0MeanBankTarget432 (M:=M) step) (actualX0MeanBankWeight432 step)

def actualX0CenteredOccurrenceMatrix432 (step:ActualOrdinaryHistoryStep):Matrix
    (Paper.Lattice N) (Paper.Lattice N×Fin 4) ℂ:=
  actualX0FirstOccurrenceMatrix432 (M:=M) step-actualX0MeanOccurrenceMatrix432 (M:=M) step

def actualX0CenteredOccurrenceMajorant432 (step:ActualOrdinaryHistoryStep):Matrix
    (Paper.Lattice N) (Paper.Lattice N×Fin 4) ℝ:=
  actualX0FirstOccurrenceMajorant432 (M:=M) step+actualX0MeanOccurrenceMajorant432 (M:=M) step

theorem actualX0CenteredOccurrenceBound432 (step:ActualOrdinaryHistoryStep)
    (x:Paper.Lattice N)(e:Paper.Lattice N×Fin 4):
    ‖actualX0CenteredOccurrenceMatrix432 (M:=M) step x e‖≤
      actualX0CenteredOccurrenceMajorant432 (M:=M) step x e:=by
  unfold actualX0CenteredOccurrenceMatrix432 actualX0CenteredOccurrenceMajorant432
  rw [Matrix.sub_apply,Matrix.add_apply]
  apply (norm_sub_le _ _).trans
  apply add_le_add
  · apply actualPhysicalOccurrenceMajorantBound432
    · unfold actualX0FirstBankWeight432;positivity
    · intro q
      unfold actualX0FirstBankSign432 actualRectAxisSign432
      split <;> norm_num
  · apply actualPhysicalOccurrenceMajorantBound432
    · unfold actualX0MeanBankWeight432;positivity
    · intro q
      unfold actualX0MeanBankSign432 actualRectAxisSign432
      split <;> norm_num

/-- Literal source-row fibre just reorders actual endpoint,
order and axis labels. No new samples. -/
def actualX0FirstRowFiberEquiv432 (step:ActualOrdinaryHistoryStep)(x:Paper.Lattice N):
    {q:ActualX0FirstBankKey432 (N:=N) step//actualX0FirstBankSource432 step q=x}≃
      ActualRectPairRowPath432 (ActualStationarySide432 step)
        (actualOrdinaryStationaryRectangleCentralMember432 step x) where
  toFun q:=by
    rcases q with ⟨⟨i,x',b,π,k⟩,hx⟩
    change x'=x at hx
    subst x'
    exact ⟨b,π,i,k⟩
  invFun q:=⟨⟨q.2.2.1,x,q.1,q.2.1,q.2.2.2⟩,rfl⟩
  left_inv q:=by rcases q with ⟨⟨i,x',b,π,k⟩,hx⟩;change x'=x at hx;subst x';rfl
  right_inv q:=rfl

def actualX0MeanRowFiberEquiv432 (step:ActualOrdinaryHistoryStep)(x:Paper.Lattice N):
    {q:ActualX0MeanBankKey432 (N:=N) step//actualX0MeanBankSource432 step q=x}≃
      (Σ d:ActualFirstVariableOffsetChoice step.L step.J,
        ActualRectPairRowPath432 (ActualStationarySide432 step) (actualStationarySampleMember432 step d)) where
  toFun q:=by
    rcases q with ⟨⟨i,x',d,b,π,k⟩,hx⟩
    change x'=x at hx;subst x'
    exact ⟨d,b,π,i,k⟩
  invFun q:=⟨⟨q.2.2.2.1,x,q.1,q.2.1,q.2.2.1,q.2.2.2.2⟩,rfl⟩
  left_inv q:=by rcases q with ⟨⟨i,x',d,b,π,k⟩,hx⟩;change x'=x at hx;subst x';rfl
  right_inv q:=rfl

def actualX0FirstColFiberEquiv432 (step:ActualOrdinaryHistoryStep)(e:Paper.Lattice N×Fin 4):
    {q:ActualX0FirstBankKey432 (N:=N) step//actualX0FirstBankTarget432 (M:=M) step q=e}≃
      ActualX0FirstPathHit432 (M:=M) step e.2 e.1 where
  toFun q:=by
    rcases q with ⟨⟨i,p⟩,he⟩
    have hi:i=e.2:=congrArg Prod.snd he
    subst i
    exact ⟨p,congrArg Prod.fst he⟩
  invFun q:=⟨⟨e.2,q.val⟩,Prod.ext q.property rfl⟩
  left_inv q:=by rcases q with ⟨⟨i,p⟩,he⟩;have hi:i=e.2:=congrArg Prod.snd he;subst i;rfl
  right_inv q:=rfl

def actualX0MeanColFiberEquiv432 (step:ActualOrdinaryHistoryStep)(e:Paper.Lattice N×Fin 4):
    {q:ActualX0MeanBankKey432 (N:=N) step//actualX0MeanBankTarget432 (M:=M) step q=e}≃
      ActualX0MeanPathHit432 (M:=M) step e.2 e.1 where
  toFun q:=by
    rcases q with ⟨⟨i,p⟩,he⟩
    have hi:i=e.2:=congrArg Prod.snd he
    subst i
    exact ⟨p,congrArg Prod.fst he⟩
  invFun q:=⟨⟨e.2,q.val⟩,Prod.ext q.property rfl⟩
  left_inv q:=by rcases q with ⟨⟨i,p⟩,he⟩;have hi:i=e.2:=congrArg Prod.snd he;subst i;rfl
  right_inv q:=rfl

theorem actualX0CenteredOccurrenceRowBound432 (step:ActualOrdinaryHistoryStep)
    (x:Paper.Lattice N):
    (∑e:Paper.Lattice N×Fin 4,actualX0CenteredOccurrenceMajorant432 (M:=M) step x e)≤
      8*((ActualStationarySide432 step-1:ℕ):ℝ):=by
  unfold actualX0CenteredOccurrenceMajorant432 actualX0FirstOccurrenceMajorant432
    actualX0MeanOccurrenceMajorant432
  simp only [Matrix.add_apply,Finset.sum_add_distrib]
  rw [actualPhysicalOccurrenceRowMass432,actualPhysicalOccurrenceRowMass432,
    Fintype.card_congr (actualX0FirstRowFiberEquiv432 step x),
    Fintype.card_congr (actualX0MeanRowFiberEquiv432 step x)]
  have hn:0<(ActualStationarySide432 step:ℝ):=by
    exact_mod_cast (show 0<ActualStationarySide432 step by unfold ActualStationarySide432;omega)
  have hL:0<(step.L:ℝ):=by exact_mod_cast step.hL
  have h1:=actualRectPairNormalizedRowMassBound432 (ActualStationarySide432 step) (by
    unfold ActualStationarySide432;omega) (actualOrdinaryStationaryRectangleCentralMember432 step x)
  have hCount:Fintype.card (Σ d:ActualFirstVariableOffsetChoice step.L step.J,
      ActualRectPairRowPath432 (ActualStationarySide432 step) (actualStationarySampleMember432 step d))≤
      step.L^(4*step.J)*(ActualStationarySide432 step)^4*24*(4*(ActualStationarySide432 step-1)):=by
    rw [Fintype.card_sigma]
    calc
      _≤∑d:ActualFirstVariableOffsetChoice step.L step.J,
          (ActualStationarySide432 step)^4*24*(4*(ActualStationarySide432 step-1)):=
        Finset.sum_le_sum (fun d _=>actualRectPairRowPathCount432 _ _)
      _=_:=by simp [ActualFirstVariableOffsetChoice,Fintype.card_fun,nsmul_eq_mul,pow_mul,mul_assoc]
  have h2:actualX0MeanBankWeight432 step*
      (Fintype.card (Σ d:ActualFirstVariableOffsetChoice step.L step.J,
      ActualRectPairRowPath432 (ActualStationarySide432 step) (actualStationarySampleMember432 step d)):ℝ)≤
      4*((ActualStationarySide432 step-1:ℕ):ℝ):=by
    unfold actualX0MeanBankWeight432
    have hcast:(Fintype.card (Σ d:ActualFirstVariableOffsetChoice step.L step.J,
        ActualRectPairRowPath432 (ActualStationarySide432 step) (actualStationarySampleMember432 step d)):ℝ)≤
        (step.L:ℝ)^(4*step.J)*(ActualStationarySide432 step:ℝ)^4*24*
          (4*((ActualStationarySide432 step-1:ℕ):ℝ)):=by exact_mod_cast hCount
    rw [one_div,mul_comm,←div_eq_mul_inv]
    apply (div_le_iff₀ (by positivity)).mpr
    exact hcast.trans_eq (by ring)
  have h1':actualX0FirstBankWeight432 step*(Fintype.card (ActualRectPairRowPath432
      (ActualStationarySide432 step) (actualOrdinaryStationaryRectangleCentralMember432 step x)):ℝ)≤
      4*((ActualStationarySide432 step-1:ℕ):ℝ):=by
    simpa [actualRectPairNormalizedRowMass432,actualX0FirstBankWeight432,div_eq_mul_inv,mul_comm] using h1
  linarith

theorem actualX0CenteredOccurrenceColBound432 (step:ActualOrdinaryHistoryStep)
    (hNM:N.val=step.L*M.val)(hJ:0<step.J)(e:Paper.Lattice N×Fin 4):
    (∑x:Paper.Lattice N,actualX0CenteredOccurrenceMajorant432 (M:=M) step x e)≤
      2*(ActualStationarySide432 step:ℝ)*((2*step.J+6:ℕ):ℝ)^4:=by
  unfold actualX0CenteredOccurrenceMajorant432 actualX0FirstOccurrenceMajorant432
    actualX0MeanOccurrenceMajorant432
  simp only [Matrix.add_apply,Finset.sum_add_distrib]
  rw [actualPhysicalOccurrenceColMass432,actualPhysicalOccurrenceColMass432,
    Fintype.card_congr (actualX0FirstColFiberEquiv432 (M:=M) step e),
    Fintype.card_congr (actualX0MeanColFiberEquiv432 (M:=M) step e)]
  simpa [actualX0FirstPhysicalColumnMass432,actualX0MeanPhysicalColumnMass432,
    actualX0FirstBankWeight432,actualX0MeanBankWeight432,div_eq_mul_inv,mul_comm] using
    actualX0CenteredColumnMassBound432 step hNM hJ e.2 e.1

theorem actualX0CenteredOccurrenceSchur432 (step:ActualOrdinaryHistoryStep)
    (hNM:N.val=step.L*M.val)(hJ:0<step.J)(u:Paper.Lattice N×Fin 4→ℂ):
    (∑x:Paper.Lattice N,‖(actualX0CenteredOccurrenceMatrix432 (M:=M) step).mulVec u x‖^2)≤
      16*((ActualStationarySide432 step-1:ℕ):ℝ)*(ActualStationarySide432 step:ℝ)*
        ((2*step.J+6:ℕ):ℝ)^4*∑e:Paper.Lattice N×Fin 4,‖u e‖^2:=by
  have h:=actualPhysicalWeightedSchurSquare432
    (actualX0CenteredOccurrenceMatrix432 (M:=M) step) (actualX0CenteredOccurrenceMajorant432 (M:=M) step)
    (8*((ActualStationarySide432 step-1:ℕ):ℝ))
    (2*(ActualStationarySide432 step:ℝ)*((2*step.J+6:ℕ):ℝ)^4)
    (by positivity) (by positivity) (actualX0CenteredOccurrenceBound432 step)
      (actualX0CenteredOccurrenceRowBound432 (M:=M) step)
      (actualX0CenteredOccurrenceColBound432 step hNM hJ) u
  exact h.trans_eq (by ring)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualX0CenteredOccurrenceSchur432
