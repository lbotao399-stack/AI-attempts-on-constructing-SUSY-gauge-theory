import ActualFirstSignedHardOddRoot432
import ActualFirstNativeOddHardSiteTwice432

/-! Exact original signed fine pull commutes with the literal hard two
stored product, using its true odd pivot. In a negative orientation,
both actual raw stored predecessors reverse their order before inversion.
This supplies the true all-H soft MID input, not an independent fitted
signed cochain. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01
noncomputable section
variable (N:ℕ+)

theorem actualFirstSignedFineSiteStep432(h:ActualFirstSignedChannel432)(center:Paper.Lattice N)
    (x:Paper.Lattice (N*2))(i:Fin 4):
    actualFirstSignedFineSiteAt432 N h center (x+Paper.unitStep i)=
      if h.2 i then actualFirstSignedFineSiteAt432 N h center x+Paper.unitStep (h.1 i)
      else actualFirstSignedFineSiteAt432 N h center x-Paper.unitStep (h.1 i):=by
  unfold actualFirstSignedFineSiteAt432
  rw [show x+Paper.unitStep i-Paper.fineSite center=(x-Paper.fineSite center)+Paper.unitStep i by abel,
    actualFirstSignedSiteUnitStep432]
  cases hs:h.2 i <;> simp [hs] <;> abel

def actualFirstSignedMIDStoredAt432(h:ActualFirstSignedChannel432)(center:Paper.Lattice N)
    (e:Paper.Lattice N×Fin 4):Paper.Lattice N×Fin 4:=
  let y:=actualFirstSignedMIDSiteAt432 N h center e.1
  let j:=h.1 e.2
  (if h.2 e.2 then y else y-Paper.unitStep j,j)

theorem actualFirstSignedHardTwoStored432(h:ActualFirstSignedChannel432)(center:Paper.Lattice N)
    (e:Paper.Lattice N×Fin 4):
    let q:=actualFirstSignedMIDStoredAt432 N h center e
    if h.2 e.2 then
      actualFirstSignedFineStoredAt432 N h center (Paper.fineSite e.1,e.2)=
        (Paper.fineSite q.1,q.2) ∧
      actualFirstSignedFineStoredAt432 N h center (Paper.fineSite e.1+Paper.unitStep e.2,e.2)=
        (Paper.fineSite q.1+Paper.unitStep q.2,q.2)
    else
      actualFirstSignedFineStoredAt432 N h center (Paper.fineSite e.1,e.2)=
        (Paper.fineSite q.1+Paper.unitStep q.2,q.2) ∧
      actualFirstSignedFineStoredAt432 N h center (Paper.fineSite e.1+Paper.unitStep e.2,e.2)=
        (Paper.fineSite q.1,q.2):=by
  classical
  rcases e with ⟨y,i⟩
  let z:=actualFirstSignedMIDSiteAt432 N h center y
  let j:=h.1 i
  have h1:actualFirstSignedFineSiteAt432 N h center (Paper.fineSite y)=Paper.fineSite z:=
    actualFirstSignedFineOddRoot432 N h center y
  have h2:=actualFirstSignedFineSiteStep432 N h center (Paper.fineSite y) i
  rw [h1] at h2
  cases hs:h.2 i
  · simp only [hs,Bool.false_eq_true,if_false] at h2 ⊢
    have h3:=actualFirstOddHardSiteTwice432 N (z-Paper.unitStep j) j
    rw [sub_add_cancel] at h3
    unfold actualFirstSignedMIDStoredAt432 actualFirstSignedFineStoredAt432
    simp only [hs,Bool.false_eq_true,if_false,h1,h2]
    change (Paper.fineSite z-Paper.unitStep j,j)=(Paper.fineSite (z-Paper.unitStep j)+Paper.unitStep j,j)∧
      (Paper.fineSite z-Paper.unitStep j-Paper.unitStep j,j)=(Paper.fineSite (z-Paper.unitStep j),j)
    rw [h3]
    constructor <;> congr 1 <;> abel
  · simp only [hs,if_true] at h2 ⊢
    unfold actualFirstSignedMIDStoredAt432 actualFirstSignedFineStoredAt432
    simp [hs,h1,h2,z,j]

theorem actualFirstSignedHardMIDRead432(h:ActualFirstSignedChannel432)(center:Paper.Lattice N)
    (U:Paper.GaugeField (N*2))(e:Paper.Lattice N×Fin 4):
    Paper.fermionLinks (actualFirstSignedFinePullFieldAt432 N h center U) e=
      if h.2 e.2 then Paper.fermionLinks U (actualFirstSignedMIDStoredAt432 N h center e)
      else (Paper.fermionLinks U (actualFirstSignedMIDStoredAt432 N h center e))⁻¹:=by
  have hr:=actualFirstSignedHardTwoStored432 N h center e
  dsimp only at hr
  unfold Paper.fermionLinks actualFirstSignedFinePullFieldAt432
  cases hs:h.2 e.2
  · simp only [hs,Bool.false_eq_true,if_false] at hr ⊢
    rw [hr.1,hr.2,mul_inv_rev]
  · simp only [hs,if_true] at hr ⊢
    rw [hr.1,hr.2]

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstSignedHardTwoStored432
#print axioms Step17Source.Occupied.HardTwo.actualFirstSignedHardMIDRead432
