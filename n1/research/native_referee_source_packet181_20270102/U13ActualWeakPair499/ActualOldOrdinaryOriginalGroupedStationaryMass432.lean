import ActualOldOrdinaryOriginalCompressionShapes432
import ActualOldOrdinaryOriginalStationaryBMass432
import ActualOldOrdinaryOriginalGroupedZeroReserve432
import ActualOldOrdinaryOriginalGroupedLinear432
/-! The literal retained original stationary branch: same true
incoming Gin with flat zero coefficient (not deleted labels).
Its grouped canonical extra route weight is paid by the actual
reserve of the same Gin and P; complete stationary B grouped
mass is small conditional on that actual prior Gin bound. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix BigOperators ENNReal
set_option maxHeartbeats 1300000
attribute [local instance] Classical.propDecidable
variable {N:ℕ}[NeZero N]{Read:Type}
theorem actualOldOrdinaryOriginalStationaryCFlatZero432
    (Gin P:ActualOldOrdinaryOriginalFineBank432 N Read)
    (i j:ActualOldOrdinaryOriginalNativeSpin432 N)(p:(actualOldOrdinaryOriginalColorStationaryC432 (Gin.scale 0) P).Path i j):
    (actualOldOrdinaryOriginalColorStationaryC432 (Gin.scale 0) P).coeff i j p=0:=by
  change (Σ k:ActualOldOrdinaryOriginalNativeSpin432 N,
    ((ActualCountableColorPath.one.add (P.scale (-1))).mul (Gin.scale 0)).Path i k×P.Path k j) at p
  rcases p with ⟨k,p,q⟩
  change (Σ l:ActualOldOrdinaryOriginalNativeSpin432 N,
    (ActualCountableColorPath.one.add (P.scale (-1))).Path i l×Gin.Path l k) at p
  rcases p with ⟨l,p,r⟩
  simp [actualOldOrdinaryOriginalColorStationaryC432,ActualCountableColorPath.mul,ActualCountableColorPath.scale]

theorem actualOldOrdinaryOriginalGroupedStationaryMass432
    (Gin Gin2 P P2 Pf:ActualOldOrdinaryOriginalFineBank432 N Read)
    (hP:ActualOldOrdinaryOriginalShape432 P Pf)
    (a:ℝ)(ha:0≤a)
    (rGin:ActualOldOrdinaryOriginalPathReserve432 a Gin Gin2)(rP:ActualOldOrdinaryOriginalPathReserve432 a P P2)
    (site:ActualOldOrdinaryOriginalNativeSpin432 N→Fin 4→ZMod N)
    (U:((Fin 4→ZMod N)×Fin 4)→SU2)(readF:((Fin 4→ZMod N)×Fin 4)→List Read)
    (g p:ℝ≥0∞)(hGin:(∀i c,Gin2.positiveRowMass i c≤g)∧(∀j e,Gin2.positiveColumnMass j e≤g))
    (hP2:(∀i c,P2.positiveRowMass i c≤p)∧(∀j e,P2.positiveColumnMass j e≤p))
    (x:ActualOldOrdinaryOriginalNativeSpin432 N)(c:Fin 3):
    let hG:ActualOldOrdinaryOriginalShape432 Gin (Gin.scale 0):=⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl,fun _ _ _=>rfl,fun _ _ _=>rfl⟩
    let B:=actualOldOrdinaryOriginalColorStationaryB432 Gin P
    let Bf:=actualOldOrdinaryOriginalColorStationaryB432 (Gin.scale 0) Pf
    let G:=actualOldOrdinaryOriginalGroupedEnd432 N B Bf (actualOldOrdinaryOriginalStationaryBShape432 hG hP).equiv site U readF a
    G.positiveRowMass x c≤(1+p)*g*p ∧ G.positiveColumnMass x c≤(1+p)*g*p:=by
  let hG:ActualOldOrdinaryOriginalShape432 Gin (Gin.scale 0):=⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl,fun _ _ _=>rfl,fun _ _ _=>rfl⟩
  let O:ActualOldOrdinaryOriginalFineBank432 N Read:=ActualCountableColorPath.one
  let hO:=ActualOldOrdinaryOriginalShape432.refl O
  let C:=actualOldOrdinaryOriginalColorStationaryC432 Gin P
  let Cf:=actualOldOrdinaryOriginalColorStationaryC432 (Gin.scale 0) Pf
  let hC:ActualOldOrdinaryOriginalShape432 C Cf:=(((hO.add (hP.scale (-1) (-1))).mul hG).mul hP)
  let G:=actualOldOrdinaryOriginalGroupedEnd432 N (O.add C) (O.add Cf) (hO.add hC).equiv site U readF a
  let R:=actualOldOrdinaryOriginalGroupedEnd432 N C Cf hC.equiv site U readF a
  have hReserve:ActualOldOrdinaryOriginalPathReserve432 a C (actualOldOrdinaryOriginalColorStationaryC432 Gin2 P2):=
      ((((ActualOldOrdinaryOriginalPathReserve432.one a).add (rP.scale (-1))).mul ha rGin).mul ha rP)
  have hZ:=actualOldOrdinaryOriginalStationaryCFlatZero432 Gin Pf
  have hM:=actualOldOrdinaryOriginalGroupedZeroMassReserve432 N a hReserve hC.equiv hZ site U readF x x c c
  have hS:=actualOldOrdinaryOriginalStationaryMass432 Gin2 P2 g p hGin.1 hGin.2 hP2.1 hP2.2 x c
  have hsplit i j c e:G.positiveEntryMass i j c e=R.positiveEntryMass i j c e:=by
    have hh:=actualOldOrdinaryOriginalGroupedAddMass432 N O O C Cf hO hC site U readF a i j c e
    change _=R.positiveEntryMass i j c e
    refine hh.trans ?_
    rw [actualOldOrdinaryOriginalGroupedOneZero432,zero_add]
  change G.positiveRowMass x c≤_ ∧ G.positiveColumnMass x c≤_
  constructor
  · unfold ActualCountableColorPath.positiveRowMass
    simp only [hsplit]
    exact hM.1.trans hS.1
  · unfold ActualCountableColorPath.positiveColumnMass
    simp only [hsplit]
    exact hM.2.trans hS.2.1
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalStationaryCFlatZero432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalGroupedStationaryMass432
