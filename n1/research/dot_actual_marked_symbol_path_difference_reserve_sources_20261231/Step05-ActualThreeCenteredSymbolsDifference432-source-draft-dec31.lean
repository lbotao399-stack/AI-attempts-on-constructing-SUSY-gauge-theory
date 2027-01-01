import ActualThreeListBranchPathAllOutput432

/-! EXACT coefficient-level trilinear receiver of the actual
three-list complete physical W, after the ORIGINAL raw centering,
inherited external order and whole comparison CAR have occurred.
This is a rebind of the actual finite basis sum, not a new W
fixture. All differences are grouped before absolute values.
-/
noncomputable section
namespace Step17Source.Occupied.Marked
open Paper.ActualAuthorGeneratedExteriorRead432
  OriginalActualCompletePathMatrix948 OriginalActualThreeListOpenPairPaths851
  OriginalActualThreeListArgumentMatrices948
open XuGap.ActualThreeListCompleteWick851 XuGap.ActualExteriorCoefficientRead851
open scoped BigOperators
variable {N M:ℕ+}
variable (Pplus J Pc Pminus P M0 Mc:PathMatrix (Slot N) (Slot N))
variable (Ep:PathMatrix (Slot M) (Slot N))(Eh:PathMatrix (Slot N) (Slot M))(h:ℝ)

def actualPhysicalCenteredSymbolsSource432
    (R:OutExt N)(O C:InheritedPhysicalExt N):GraphExt (Slot M):=
  ∑ A:Finset (Slot N),∑ B:Finset (SignedSlot (Slot N)),∑ D:Finset (SignedSlot (Slot N)),
    ((h:ℂ)^(actualThreeListBranchWord A B D).length*
      (actualOutputCoefficient A R*actualOutputCoefficient B O*actualOutputCoefficient D C)) •
      actualBranchWeightedPathVector A B D Pplus J Pc Pminus P M0 Mc Ep Eh h

/-- It is the literal ORIGINAL physical source, with unchanged
canonical branches, contact and source signs already centered. -/
theorem actualPhysicalCenteredSymbolsRebind432
    (raw:Paper.Grassmann N)(old:InheritedPhysicalExt N)
    (comparison:List (List (PhysicalComparisonTerm (Slot N)))):
    actualCompleteWeightedPhysicalPathSource raw old comparison
      Pplus J Pc Pminus P M0 Mc Ep Eh h=
    actualPhysicalCenteredSymbolsSource432 Pplus J Pc Pminus P M0 Mc Ep Eh h
      (actualWholeRawCentered N raw) old (actualWholeComparisonSymbol comparison):=rfl

theorem actualPhysicalCenteredSymbolsRawSub432 (Rp Rm:OutExt N)(O C:InheritedPhysicalExt N):
    actualPhysicalCenteredSymbolsSource432 Pplus J Pc Pminus P M0 Mc Ep Eh h (Rp-Rm) O C=
    actualPhysicalCenteredSymbolsSource432 Pplus J Pc Pminus P M0 Mc Ep Eh h Rp O C-
    actualPhysicalCenteredSymbolsSource432 Pplus J Pc Pminus P M0 Mc Ep Eh h Rm O C:=by
  classical
  unfold actualPhysicalCenteredSymbolsSource432
  simp_rw [map_sub,sub_mul,mul_sub,sub_smul,Finset.sum_sub_distrib]

theorem actualPhysicalCenteredSymbolsOldSub432 (R:OutExt N)(Op Om C:InheritedPhysicalExt N):
    actualPhysicalCenteredSymbolsSource432 Pplus J Pc Pminus P M0 Mc Ep Eh h R (Op-Om) C=
    actualPhysicalCenteredSymbolsSource432 Pplus J Pc Pminus P M0 Mc Ep Eh h R Op C-
    actualPhysicalCenteredSymbolsSource432 Pplus J Pc Pminus P M0 Mc Ep Eh h R Om C:=by
  classical
  unfold actualPhysicalCenteredSymbolsSource432
  simp_rw [map_sub,mul_sub,sub_mul,sub_smul,Finset.sum_sub_distrib]

theorem actualPhysicalCenteredSymbolsComparisonSub432 (R:OutExt N)(O Cp Cm:InheritedPhysicalExt N):
    actualPhysicalCenteredSymbolsSource432 Pplus J Pc Pminus P M0 Mc Ep Eh h R O (Cp-Cm)=
    actualPhysicalCenteredSymbolsSource432 Pplus J Pc Pminus P M0 Mc Ep Eh h R O Cp-
    actualPhysicalCenteredSymbolsSource432 Pplus J Pc Pminus P M0 Mc Ep Eh h R O Cm:=by
  classical
  unfold actualPhysicalCenteredSymbolsSource432
  simp_rw [map_sub,mul_sub,sub_smul,Finset.sum_sub_distrib]

/-- Exact THREE-list telescoping at same primitive rows, not an
absolute sum of both complete input words. This includes changing
the whole comparison CAR symbol and whole raw contact polynomial
as already centered, not replacing their ordered branch signs. -/
theorem actualPhysicalCenteredSymbolsDifference432
    (Rp Rm:OutExt N)(Op Om Cp Cm:InheritedPhysicalExt N):
    actualPhysicalCenteredSymbolsSource432 Pplus J Pc Pminus P M0 Mc Ep Eh h Rp Op Cp-
    actualPhysicalCenteredSymbolsSource432 Pplus J Pc Pminus P M0 Mc Ep Eh h Rm Om Cm=
    actualPhysicalCenteredSymbolsSource432 Pplus J Pc Pminus P M0 Mc Ep Eh h (Rp-Rm) Op Cp+
    actualPhysicalCenteredSymbolsSource432 Pplus J Pc Pminus P M0 Mc Ep Eh h Rm (Op-Om) Cp+
    actualPhysicalCenteredSymbolsSource432 Pplus J Pc Pminus P M0 Mc Ep Eh h Rm Om (Cp-Cm):=by
  rw [actualPhysicalCenteredSymbolsRawSub432,actualPhysicalCenteredSymbolsOldSub432,
    actualPhysicalCenteredSymbolsComparisonSub432]
  abel

/-- ORIGINAL all-output physical branch bound, after the three
complete canonical symbols have been formed. Same true path row
rates and physical h powers, no count per output basis. -/
theorem actualPhysicalCenteredSymbolsCap432
    (R:OutExt N)(O C:InheritedPhysicalExt N)(s b:ℝ)(hh:0<h)(hb:0<b)(hs:0≤s)
    (hO:PathRow (actualOpenPath Pplus J Pc Pminus P Ep Eh) s)
    (hPair:PathRow (actualContinuedPairPath Pplus J Pc Pminus P M0 Mc) b)
    (hOw:weightGEOne (actualOpenPath Pplus J Pc Pminus P Ep Eh))
    (hPw:weightGEOne (actualContinuedPairPath Pplus J Pc Pminus P M0 Mc)):
    let r:=s+2*(Real.sqrt b/h)
    actualExteriorL1 (actualPhysicalCenteredSymbolsSource432 Pplus J Pc Pminus P M0 Mc Ep Eh h R O C)≤
      actualInputExteriorRadius (h*r) R*actualInputExteriorRadius (h*r) O*
        actualInputExteriorRadius (h*r) C:=by
  classical
  intro r
  have hr:0≤r:=by unfold r;positivity
  unfold actualPhysicalCenteredSymbolsSource432 actualInputExteriorRadius
  refine (Step17Source.Occupied.HardTwo.actualExteriorL1_sum' _).trans ?_
  calc
    _≤∑A:Finset (Slot N),∑B:Finset (SignedSlot (Slot N)),∑D:Finset (SignedSlot (Slot N)),
      (h*r)^(actualThreeListBranchWord A B D).length*
        ‖actualOutputCoefficient A R*actualOutputCoefficient B O*actualOutputCoefficient D C‖:=by
      apply Finset.sum_le_sum
      intro A _
      apply (Step17Source.Occupied.HardTwo.actualExteriorL1_sum' _).trans
      apply Finset.sum_le_sum
      intro B _
      apply (Step17Source.Occupied.HardTwo.actualExteriorL1_sum' _).trans
      apply Finset.sum_le_sum
      intro D _
      rw [Step17Source.Occupied.HardTwo.actualExteriorL1_smul',norm_mul,norm_pow,
        Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh]
      have hbnd:=actualWeightedPathVector_allOutput (actualThreeListBranchKey A B D)
        (actualOpenPath Pplus J Pc Pminus P Ep Eh)
        (actualContinuedPairPath Pplus J Pc Pminus P M0 Mc) h s b hh hb hO hPair hOw hPw
      change _*actualExteriorL1 (actualWeightedPathVector _ _ _ h)≤_
      exact (mul_le_mul_of_nonneg_left hbnd (by positivity)).trans_eq (by rw [mul_pow];ring)
    _=_:=by
      simp_rw [actualThreeListBranchWord_length,norm_mul,pow_add]
      rw [Finset.sum_mul,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro A _
      rw [Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro B _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro D _
      ring

theorem actualCenteredOutputL1Add432(X Y:GraphExt (Slot M)):
    actualExteriorL1 (X+Y)≤actualExteriorL1 X+actualExteriorL1 Y:=by
  unfold actualExteriorL1
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro out _
  rw [map_add]
  exact norm_add_le _ _

theorem actualPhysicalCenteredSymbolsDifferenceCap432
    (Rp Rm:OutExt N)(Op Om Cp Cm:InheritedPhysicalExt N)(s b:ℝ)
    (hh:0<h)(hb:0<b)(hs:0≤s)
    (hO:PathRow (actualOpenPath Pplus J Pc Pminus P Ep Eh) s)
    (hPair:PathRow (actualContinuedPairPath Pplus J Pc Pminus P M0 Mc) b)
    (hOw:weightGEOne (actualOpenPath Pplus J Pc Pminus P Ep Eh))
    (hPw:weightGEOne (actualContinuedPairPath Pplus J Pc Pminus P M0 Mc)):
    let ρ:=h*(s+2*(Real.sqrt b/h))
    actualExteriorL1
      (actualPhysicalCenteredSymbolsSource432 Pplus J Pc Pminus P M0 Mc Ep Eh h Rp Op Cp-
       actualPhysicalCenteredSymbolsSource432 Pplus J Pc Pminus P M0 Mc Ep Eh h Rm Om Cm)≤
      actualInputExteriorRadius ρ (Rp-Rm)*actualInputExteriorRadius ρ Op*actualInputExteriorRadius ρ Cp+
      actualInputExteriorRadius ρ Rm*actualInputExteriorRadius ρ (Op-Om)*actualInputExteriorRadius ρ Cp+
      actualInputExteriorRadius ρ Rm*actualInputExteriorRadius ρ Om*actualInputExteriorRadius ρ (Cp-Cm):=by
  intro ρ
  rw [actualPhysicalCenteredSymbolsDifference432]
  have h1:=actualPhysicalCenteredSymbolsCap432 Pplus J Pc Pminus P M0 Mc Ep Eh h
    (Rp-Rm) Op Cp s b hh hb hs hO hPair hOw hPw
  have h2:=actualPhysicalCenteredSymbolsCap432 Pplus J Pc Pminus P M0 Mc Ep Eh h
    Rm (Op-Om) Cp s b hh hb hs hO hPair hOw hPw
  have h3:=actualPhysicalCenteredSymbolsCap432 Pplus J Pc Pminus P M0 Mc Ep Eh h
    Rm Om (Cp-Cm) s b hh hb hs hO hPair hOw hPw
  apply (actualCenteredOutputL1Add432 _ _).trans
  exact add_le_add ((actualCenteredOutputL1Add432 _ _).trans
    (add_le_add h1 h2)) h3

end Step17Source.Occupied.Marked
