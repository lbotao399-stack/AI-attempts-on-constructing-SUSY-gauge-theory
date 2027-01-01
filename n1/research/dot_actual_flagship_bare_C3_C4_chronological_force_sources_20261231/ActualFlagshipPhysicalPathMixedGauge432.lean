import ActualFlagshipColorBracketAlgebra432
import ActualOrdinaryJointPhysicalGaugeRows432

/-! True stored signed-path mixed gauge coefficient. Pure finite
ordered Lie algebra identity, valid for every actual lifted path
including winding; no arbitrary nonlinear row premise. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators Matrix
variable {N:ℕ+}

theorem actualFlagshipOrientedGaugeRead432
    (u:ActualJointGaugeSite432 N→ℝ)(x:Paper.Lattice N)(e:Step)(c:Fin 3):
    actualOrdinaryOrientedPotential (actualOrdinaryJointRfine432 u) x e c=
      u (x,c)-u (actualOccupiedPaperEnd x e,c):=by
  rcases e with i|i <;>
    simp [actualOrdinaryOrientedPotential,actualOrdinaryJointRfine432,
      actualOccupiedPaperPositiveRead,actualOccupiedPaperEnd] <;> ring

theorem actualFlagshipOrientedMixedGaugeRead432
    (A:FirstStationaryPotential N)(u:ActualJointGaugeSite432 N→ℝ)
    (x:Paper.Lattice N)(e:Step)(c:Fin 3):
    actualOrdinaryOrientedPotential (actualFlagshipMixedGaugeFine432 A u) x e c=
      (1/2:ℝ)*actualOrdinaryColorBracket
        (fun d=>u (x,d)+u (actualOccupiedPaperEnd x e,d))
        (actualOrdinaryOrientedPotential A x e) c:=by
  rcases e with i|i
  · rfl
  · simp only [actualOrdinaryOrientedPotential,actualFlagshipMixedGaugeFine432,
      actualOccupiedPaperPositiveRead,actualOccupiedPaperEnd,
      actualFlagshipColorBracketExplicit432]
    split <;> try split <;> ring

theorem actualFlagshipPathLinearAdd432
    (A H:FirstStationaryPotential N)(c:Fin 3)
    (x:Paper.Lattice N)(p:List Step):
    actualStationaryLinearPathIntegral (A+H) c x p=
      actualStationaryLinearPathIntegral A c x p+
        actualStationaryLinearPathIntegral H c x p:=by
  simpa using actualLinearPathIntegral_add_smul A H 1 c x p

theorem actualFlagshipPathMixedGauge432
    (A:FirstStationaryPotential N)(u:ActualJointGaugeSite432 N→ℝ)
    (x:Paper.Lattice N)(p:List Step)(c:Fin 3):
    let r:=actualOrdinaryJointRfine432 u
    let b:=actualFlagshipMixedGaugeFine432 A u
    actualOrdinaryPathQuadratic (A+r) x p c-
      actualOrdinaryPathQuadratic A x p c-actualOrdinaryPathQuadratic r x p c+
      actualStationaryLinearPathIntegral b c x p=
      (1/2:ℝ)*actualOrdinaryColorBracket
        (fun d=>u (x,d)+u (actualOccupiedPaperRouteEnd x p,d))
        (fun d=>actualStationaryLinearPathIntegral A d x p) c:=by
  dsimp only
  induction p generalizing x with
  | nil=>
    simp [actualOrdinaryPathQuadratic,actualStationaryLinearPathIntegral,
      actualFlagshipColorBracketExplicit432]
  | cons e p ih=>
    let z:=actualOccupiedPaperEnd x e
    have ht:=ih z
    -- The one signed first step plus its tail is the actual
    -- BCH ordered recurrence. The gauge direction telescopes
    -- on the tail; the first step uses the true predecessor.
    have htail:(fun d=>actualStationaryLinearPathIntegral
        (actualOrdinaryJointRfine432 u) d z p)=
        (fun d=>u (z,d)-u (actualOccupiedPaperRouteEnd z p,d)):=by
      funext d
      exact actualOrdinaryRfinePathTelescopes432 u d z p
    have hAstep:(fun d=>actualOrdinaryOrientedPotential (A+actualOrdinaryJointRfine432 u) x e d)=
        (fun d=>actualOrdinaryOrientedPotential A x e d+
          u (x,d)-u (z,d)):=by
      funext d
      rcases e with i|i <;>
        simp [actualOrdinaryOrientedPotential,actualOrdinaryJointRfine432,
          actualOccupiedPaperPositiveRead,actualOccupiedPaperEnd,z] <;> ring
    have hBstep:=actualFlagshipOrientedMixedGaugeRead432 A u x e c
    have hRstep:(fun d=>actualOrdinaryOrientedPotential
        (actualOrdinaryJointRfine432 u) x e d)=
        (fun d=>u (x,d)-u (z,d)):=by
      funext d
      exact actualFlagshipOrientedGaugeRead432 u x e d
    simp only [actualOrdinaryPathQuadratic,actualOccupiedPaperRouteEnd,
      actualStationaryLinearPathIntegral] at ⊢
    change _=_ 
    -- Expand the one new cross commutator, and use ht for
    -- the entire tail. The explicit iPauli bracket permits
    -- componentwise polynomial normalization.
    rw [hAstep,hRstep]
    simp_rw [actualFlagshipPathLinearAdd432]
    rw [htail]
    rcases e with i|i <;>
      simp [actualOrdinaryOrientedPotential,actualFlagshipMixedGaugeFine432,
        actualOccupiedPaperPositiveRead,actualOccupiedPaperEnd,z,
        actualFlagshipColorBracketExplicit432] at ht ⊢ <;>
      split <;> try split <;> nlinarith only [ht]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFlagshipPathMixedGauge432
