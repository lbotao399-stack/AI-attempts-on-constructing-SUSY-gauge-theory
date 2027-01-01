import ActualOrdinaryQ1ResidueAliasRead432

/-! True centered straight connector Schur price, with complex
phase perturbation at each original stored link. The row mass
is L, each physical residue column has mass L^-3; no sample
independence or cancellation bound substituted. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators Matrix

theorem actualQ1ResidueRealPhaseNorm432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (hr:∀i,(p i).im=0)(j:ActualQ1ResidueKey432 step):
    ‖actualQ1ResiduePhase432 step p j‖=1:=by
  unfold actualQ1ResiduePhase432
  rw [Complex.norm_exp]
  simp [Complex.mul_re,Complex.mul_im,Complex.div_natCast_im,hr]

theorem actualQ1ResidueSchur432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (hr:∀i,(p i).im=0)(hJ:0<step.J)
    (a:Paper.Lattice (actualOrdinaryResiduePeriod432 step)×Fin 4→ℂ):
    (∑i:Fin 4,‖(actualQ1ResidueMatrix432 step p *ᵥ a) i‖^2)≤
      (1/(step.L:ℝ))^2*
        ∑e:Paper.Lattice (actualOrdinaryResiduePeriod432 step)×Fin 4,‖a e‖^2:=by
  have hL:0<(step.L:ℝ):=by exact_mod_cast step.hL
  have h:=actualPhysicalWeightedSchurSquare432 (actualQ1ResidueMatrix432 step p)
    (actualQ1ResidueMajorant432 step) (step.L:ℝ) (1/(step.L:ℝ)^3)
    (by positivity) (by positivity)
    (by intro i e; unfold actualQ1ResidueMatrix432 actualQ1ResidueMajorant432
        exact actualPhysicalOccurrenceMajorantBound432 _ _ _ _ (by unfold actualQ1ResidueWeight432; positivity)
          (fun j=>(actualQ1ResidueRealPhaseNorm432 step p hr j).le) i e)
    (fun i=>(actualQ1ResidueRowMass432 step i).le)
    (fun e=>(actualQ1ResidueColumnMass432 step hJ e).le) a
  exact h.trans_eq (by field_simp [hL.ne']; ring)

theorem actualQ1StoredOffsetBound432 (step:ActualOrdinaryHistoryStep)(j:ActualQ1ResidueKey432 step)
    (i:Fin 4):
    |actualQ1LiftedStoredOffset432 step j i|≤(actualOrdinaryStationaryPatchRadius432 step:ℤ):=by
  have hS:=actualOrdinaryStationarySampleOffsetBound432 step j.2.1 i
  have hL:0<step.L:=step.hL
  have hslot(k:Fin step.J):|((j.2.1 k i).val:ℤ)-(((step.L-1)/2:ℕ):ℤ)|≤(step.L:ℤ):=by
    have h:=(j.2.1 k i).isLt
    omega
  have hSample:|actualFirstVariableOffset step.L step.J j.2.1 i|≤(step.J:ℤ)*(step.L:ℤ):=by
    unfold actualFirstVariableOffset
    exact (abs_sum_le_sum_abs _ _).trans (by
      exact (Finset.sum_le_sum (fun k _=>hslot k)).trans_eq (by simp [nsmul_eq_mul]))
  have hi:|(Pi.single j.1 (j.2.2.val:ℤ) i)|≤(step.L:ℤ):=by
    by_cases h:i=j.1 <;> simp [Pi.single_apply,h] <;> omega
  unfold actualQ1LiftedStoredOffset432
  have hb:= (abs_add_le (actualFirstVariableOffset step.L step.J j.2.1 i)
    (Pi.single j.1 (j.2.2.val:ℤ) i)).trans (add_le_add hSample hi)
  unfold actualOrdinaryStationaryPatchRadius432
  exact hb.trans (by
    push_cast [Nat.cast_sub (by positivity:1≤(step.J+3)*step.L)]
    nlinarith)

theorem actualQ1ResidueCenterOffsetZero432 (step:ActualOrdinaryHistoryStep):
    actualOrdinaryStationaryOffset step.L
      (actualSmoothRoot (N:=actualOrdinaryResiduePeriod432 step) step.L (0:Paper.Lattice (1:ℕ+)))=0:=by
  funext i
  have h:((step.L-1)/2)<step.L:=by have hL:=step.hL; omega
  unfold actualOrdinaryStationaryOffset actualSmoothRoot actualOrdinaryResiduePeriod432
  simp [ZMod.val_natCast_of_lt h,Nat.mod_eq_of_lt h]

theorem actualQ1ResiduePhaseRebind432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (j:ActualQ1ResidueKey432 step):
    actualQ1ResiduePhase432 step p j=
      actualOrdinaryX0TruePhase432 step p
        (actualSmoothRoot (N:=actualOrdinaryResiduePeriod432 step) step.L (0:Paper.Lattice (1:ℕ+)))
        (actualOrdinaryStationaryRectangleMember432 step (actualQ1LiftedStoredOffset432 step j)
          (actualQ1StoredOffsetBound432 step j)):=by
  unfold actualQ1ResiduePhase432 actualOrdinaryX0TruePhase432
  rw [actualOrdinaryStationaryRectangleMemberLift432,actualQ1ResidueCenterOffsetZero432]
  simp

theorem actualQ1ResiduePhaseDifference432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (j:ActualQ1ResidueKey432 step)
    (hSmall:actualX0ResidueDisplacementCap432 step*actualX0ResidueImagSize432 p≤1):
    ‖actualQ1ResiduePhase432 step p j-
      actualQ1ResiduePhase432 step (actualX0ResidueRealMomentum432 p) j‖≤
      actualX0ResidueDifferenceCap432 step p:=by
  rw [actualQ1ResiduePhaseRebind432,actualQ1ResiduePhaseRebind432]
  exact actualX0ResiduePhaseDifference432 step p _ _ hSmall

theorem actualQ1ResidueDifferenceMajorant432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (hSmall:actualX0ResidueDisplacementCap432 step*actualX0ResidueImagSize432 p≤1)
    (i:Fin 4)(e:Paper.Lattice (actualOrdinaryResiduePeriod432 step)×Fin 4):
    ‖actualQ1ResidueMatrix432 step p i e-
      actualQ1ResidueMatrix432 step (actualX0ResidueRealMomentum432 p) i e‖≤
      actualX0ResidueDifferenceCap432 step p*actualQ1ResidueMajorant432 step i e:=by
  unfold actualQ1ResidueMatrix432 actualQ1ResidueMajorant432
    actualPhysicalOccurrenceMatrix432 actualPhysicalOccurrenceMajorant432
  rw [←mul_sub,←Finset.sum_sub_distrib,norm_mul,Complex.norm_real,
    abs_of_nonneg (by unfold actualQ1ResidueWeight432; positivity)]
  apply (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _=>?_)))
    (by unfold actualQ1ResidueWeight432; positivity)).trans_eq
  · by_cases h:actualQ1ResidueSource432 step j=i∧actualQ1ResidueTarget432 step j=e <;>
      simp [h,actualQ1ResiduePhaseDifference432 step p j hSmall]
  · rw [←Finset.mul_sum]; ring

theorem actualQ1ResidueDifferenceSchur432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (hSmall:actualX0ResidueDisplacementCap432 step*actualX0ResidueImagSize432 p≤1)
    (hJ:0<step.J)(a:Paper.Lattice (actualOrdinaryResiduePeriod432 step)×Fin 4→ℂ):
    (∑i:Fin 4,‖((actualQ1ResidueMatrix432 step p-
      actualQ1ResidueMatrix432 step (actualX0ResidueRealMomentum432 p))*ᵥ a) i‖^2)≤
      (actualX0ResidueDifferenceCap432 step p)^2*(1/(step.L:ℝ))^2*
        ∑e:Paper.Lattice (actualOrdinaryResiduePeriod432 step)×Fin 4,‖a e‖^2:=by
  let C:=actualX0ResidueDifferenceCap432 step p
  let B:=actualQ1ResidueMajorant432 step
  have hC:0≤C:=by unfold C actualX0ResidueDifferenceCap432 actualX0ResidueDisplacementCap432 actualX0ResidueImagSize432; positivity
  have hL:0<(step.L:ℝ):=by exact_mod_cast step.hL
  have hrow (i:Fin 4):(∑e:Paper.Lattice (actualOrdinaryResiduePeriod432 step)×Fin 4,(C • B) i e)=C*(step.L:ℝ):=by
    simp [B,Matrix.smul_apply,smul_eq_mul,←Finset.mul_sum,actualQ1ResidueRowMass432]
  have hcol (e:Paper.Lattice (actualOrdinaryResiduePeriod432 step)×Fin 4):
      (∑i:Fin 4,(C • B) i e)=C*(1/(step.L:ℝ)^3):=by
    simp [B,Matrix.smul_apply,smul_eq_mul,←Finset.mul_sum,actualQ1ResidueColumnMass432 step hJ]
  have h:=actualPhysicalWeightedSchurSquare432
    (actualQ1ResidueMatrix432 step p-actualQ1ResidueMatrix432 step (actualX0ResidueRealMomentum432 p))
    (C • B) _ _ (by positivity) (by positivity)
    (fun i e=>by simpa [C,B,Matrix.smul_apply,smul_eq_mul] using actualQ1ResidueDifferenceMajorant432 step p hSmall i e)
    (fun i=>(hrow i).le) (fun e=>(hcol e).le) a
  exact h.trans_eq (by field_simp [hL.ne']; ring)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualQ1ResidueDifferenceSchur432
