import ActualCanonicalFullPredictorPatchJan02

/-! Exact parametrization by the actual per-step physical patch,
not an equality of different choices of patch radius. Both the
rounded-up choice and the older actual ordinary radius fit the
same source record. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped BigOperators

abbrev ActualFixedPatchSlot (r:ℕ) := Fin 4→Fin (2*r+1)
def actualFixedPatchLift (r:ℕ)(x:ActualFixedPatchSlot r) : Fin 4→ℤ :=
  fun i=>((x i).val:ℤ)-(r:ℤ)
def actualFixedPatchRoot (r:ℕ) : ActualFixedPatchSlot r :=
  fun _=>⟨r,by omega⟩

theorem actualFixedPatchRootLift (r:ℕ):
    actualFixedPatchLift r (actualFixedPatchRoot r)=0 := by
  funext i
  simp [actualFixedPatchLift,actualFixedPatchRoot]

theorem actualFixedPatchLiftInjective (r:ℕ):Function.Injective (actualFixedPatchLift r) := by
  intro x y h
  funext i
  apply Fin.ext
  have hi:=congrFun h i
  simp only [actualFixedPatchLift] at hi
  omega

def actualFixedPatchFromLift (r:ℕ)(z:Fin 4→ℤ)
    (hz:∀i,-(r:ℤ)≤z i∧z i≤(r:ℤ)):ActualFixedPatchSlot r :=
  fun i=>⟨Int.toNat ((r:ℤ)+z i),by have h:=hz i;omega⟩

theorem actualFixedPatchMemberLift (r:ℕ)(z:Fin 4→ℤ)
    (hz:∀i,-(r:ℤ)≤z i∧z i≤(r:ℤ)):
    actualFixedPatchLift r (actualFixedPatchFromLift r z hz)=z := by
  funext i
  have h:=hz i
  unfold actualFixedPatchLift actualFixedPatchFromLift
  simp only
  rw [Int.toNat_of_nonneg (by omega)]
  omega

/-- A genuine same-law chosen patch must contain all actual
ordered J-fold offsets. This simple sufficient condition applies
to either legitimate native integer radius choice. -/
def actualFixedPatchDrawMember (L J r:ℕ)(h:J*L≤r)
    (d:ActualFirstVariableOffsetChoice L J):ActualFixedPatchSlot r :=
  actualFixedPatchFromLift r (actualFirstVariableOffset L J d) (fun i=>by
    have b:=actualFirstVariableOffset_coarseBound L J d i
    omega)

theorem actualFixedPatchDrawMemberLift (L J r:ℕ)(h:J*L≤r)
    (d:ActualFirstVariableOffsetChoice L J):
    actualFixedPatchLift r (actualFixedPatchDrawMember L J r h d)=
      actualFirstVariableOffset L J d :=
  actualFixedPatchMemberLift r _ _

theorem actualFixedPatchFullCard (r:ℕ):
    Fintype.card (ActualFixedPatchSlot r)=(2*r+1)^4 := by
  simp [ActualFixedPatchSlot,Fintype.card_fun]

theorem actualFixedPatchRoundedAdmissible (L J:ℕ):J*L≤(J+3)*L := by
  exact Nat.mul_le_mul_right L (by omega)

theorem actualFixedPatchOlderAdmissible (L J:ℕ)(hL:0<L):J*L≤(J+3)*L-1 := by
  have h:1≤3*L:=by omega
  rw [Nat.add_mul]
  omega

/-- The exact normalized physical predictor must reuse the same
radius and its full patch map, in the raw and stationary algebra.
No inference between two otherwise admissible geometry records. -/
structure ActualFixedPredictorPatchChoice (L J:ℕ) where
  radius:ℕ
  containsDraws:J*L≤radius

def ActualFixedPredictorPatchChoice.member {L J:ℕ}(p:ActualFixedPredictorPatchChoice L J)
    (d:ActualFirstVariableOffsetChoice L J) : ActualFixedPatchSlot p.radius :=
  actualFixedPatchDrawMember L J p.radius p.containsDraws d

theorem ActualFixedPredictorPatchChoice.memberLift {L J:ℕ}(p:ActualFixedPredictorPatchChoice L J)
    (d:ActualFirstVariableOffsetChoice L J):
    actualFixedPatchLift p.radius (p.member d)=actualFirstVariableOffset L J d :=
  actualFixedPatchDrawMemberLift L J p.radius p.containsDraws d

end Step17Source.Occupied.Marked
end
#print axioms Step17Source.Occupied.Marked.actualFixedPatchRootLift
#print axioms Step17Source.Occupied.Marked.actualFixedPatchLiftInjective
#print axioms Step17Source.Occupied.Marked.actualFixedPatchMemberLift
#print axioms Step17Source.Occupied.Marked.actualFixedPatchDrawMemberLift
#print axioms Step17Source.Occupied.Marked.actualFixedPatchFullCard
#print axioms Step17Source.Occupied.Marked.actualFixedPatchRoundedAdmissible
#print axioms Step17Source.Occupied.Marked.actualFixedPatchOlderAdmissible
#print axioms Step17Source.Occupied.Marked.ActualFixedPredictorPatchChoice.memberLift
