import ActualHistoryCenteredAliasGeometry432
/-! Actual fine physical residue under arbitrary integer relative shift.
The offset convention is centered on the same old integer lift. Each of
four parent carry coordinates has exactly the usual two possible values;
the shifted residues are bijective. No summing over independent cells. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators
set_option maxHeartbeats 1200000

def actualOldOrdinaryFineShiftCarry432(L:ℕ)(r:HistAlias L)(u:Fin 4→ℤ):Fin 4→ℤ:=
  fun i=>((r i).val+u i)/(L:ℤ)

def actualOldOrdinaryFineShiftResidue432(L:ℕ)(hL:0<L)(r:HistAlias L)(u:Fin 4→ℤ):HistAlias L:=
  fun i=>⟨(((r i).val+u i)%(L:ℤ)).toNat,by
    have hLi:0<(L:ℤ):=by exact_mod_cast hL
    have h0:=Int.emod_nonneg ((r i).val+u i) hLi.ne'
    have h1:=Int.emod_lt_of_pos ((r i).val+u i) hLi
    omega⟩

theorem actualOldOrdinaryFineShiftResidueInt432(L:ℕ)(hL:0<L)(r:HistAlias L)(u:Fin 4→ℤ)(i:Fin 4):
    ((actualOldOrdinaryFineShiftResidue432 L hL r u i).val:ℤ)=((r i).val+u i)%(L:ℤ):=by
  unfold actualOldOrdinaryFineShiftResidue432
  simp only
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hL.ne'))

theorem actualOldOrdinaryFineShiftOffset432(L:ℕ)(hL:0<L)(r:HistAlias L)(u:Fin 4→ℤ)(i:Fin 4):
    actualHistAliasOffset432 L (actualOldOrdinaryFineShiftResidue432 L hL r u) i+
      (L:ℤ)*actualOldOrdinaryFineShiftCarry432 L r u i=
      actualHistAliasOffset432 L r i+u i:=by
  unfold actualHistAliasOffset432 actualOldOrdinaryFineShiftCarry432
  rw [actualOldOrdinaryFineShiftResidueInt432 L hL r u i]
  have h:=Int.emod_add_mul_ediv ((r i).val+u i) (L:ℤ)
  omega

theorem actualOldOrdinaryFineShiftCarryTwo432(L:ℕ)(hL:0<L)(r:HistAlias L)(u:Fin 4→ℤ)(i:Fin 4):
    actualOldOrdinaryFineShiftCarry432 L r u i=u i/(L:ℤ) ∨
      actualOldOrdinaryFineShiftCarry432 L r u i=u i/(L:ℤ)+1:=by
  have hLi:0<(L:ℤ):=by exact_mod_cast hL
  let a:ℤ:=((r i).val:ℤ)
  let b:=u i%(L:ℤ)
  let q:=u i/(L:ℤ)
  have ha:0≤a ∧ a<L:=by dsimp [a];omega
  have hb:0≤b ∧ b<L:=⟨Int.emod_nonneg _ hLi.ne',Int.emod_lt_of_pos _ hLi⟩
  have hu:u i=b+(L:ℤ)*q:=(Int.emod_add_mul_ediv (u i) (L:ℤ)).symm
  have hq:(a+u i)/(L:ℤ)=(a+b)/(L:ℤ)+q:=by
    rw [hu,←add_assoc,Int.add_mul_ediv_left _ _ hLi.ne']
  have h0:0≤(a+b)/(L:ℤ):=Int.ediv_nonneg (by omega) hLi.le
  have h1:(a+b)/(L:ℤ)<2:=by
    apply (Int.ediv_lt_iff_lt_mul hLi).mpr
    omega
  unfold actualOldOrdinaryFineShiftCarry432
  change (a+u i)/(L:ℤ)=q ∨ (a+u i)/(L:ℤ)=q+1
  rw [hq];omega

def actualOldOrdinaryFineShiftEquiv432(L:ℕ)(hL:0<L)(u:Fin 4→ℤ):HistAlias L≃HistAlias L where
  toFun r:=actualOldOrdinaryFineShiftResidue432 L hL r u
  invFun r:=actualOldOrdinaryFineShiftResidue432 L hL r (-u)
  left_inv r:=by
    funext i;apply Fin.ext
    have hLi:0<(L:ℤ):=by exact_mod_cast hL
    have h0:=actualOldOrdinaryFineShiftResidueInt432 L hL
      (actualOldOrdinaryFineShiftResidue432 L hL r u) (-u) i
    rw [actualOldOrdinaryFineShiftResidueInt432 L hL r u i] at h0
    simp only [Pi.neg_apply] at h0
    rw [Int.emod_add_emod,Int.add_neg_cancel_right,Int.emod_eq_of_lt (by omega) (by omega)] at h0
    exact_mod_cast h0
  right_inv r:=by
    funext i;apply Fin.ext
    have hLi:0<(L:ℤ):=by exact_mod_cast hL
    have h0:=actualOldOrdinaryFineShiftResidueInt432 L hL
      (actualOldOrdinaryFineShiftResidue432 L hL r (-u)) u i
    rw [actualOldOrdinaryFineShiftResidueInt432 L hL r (-u) i] at h0
    simp only [Pi.neg_apply] at h0
    rw [Int.emod_add_emod,neg_add_cancel_right,Int.emod_eq_of_lt (by omega) (by omega)] at h0
    exact_mod_cast h0

def actualOldOrdinaryFineShiftCarryChoice432(L:ℕ)(r:HistAlias L)(u:Fin 4→ℤ):Fin 4→Bool:=
  fun i=>decide (actualOldOrdinaryFineShiftCarry432 L r u i=u i/(L:ℤ)+1)

theorem actualOldOrdinaryFineShiftCarryChoiceExact432(L:ℕ)(hL:0<L)(r:HistAlias L)(u:Fin 4→ℤ)(i:Fin 4):
    actualOldOrdinaryFineShiftCarry432 L r u i=
      u i/(L:ℤ)+(if actualOldOrdinaryFineShiftCarryChoice432 L r u i then 1 else 0):=by
  rcases actualOldOrdinaryFineShiftCarryTwo432 L hL r u i with h|h <;>
    simp [actualOldOrdinaryFineShiftCarryChoice432,h]

theorem actualOldOrdinaryFineShiftCarryRosterCard432:Fintype.card (Fin 4→Bool)=16:=by decide
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryFineShiftOffset432
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryFineShiftEquiv432
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryFineShiftCarryChoiceExact432
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryFineShiftCarryRosterCard432
