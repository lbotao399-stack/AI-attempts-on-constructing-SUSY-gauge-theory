import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Tactic.Abel

noncomputable section
namespace Step17Source.Occupied.Marked

abbrev ActualStationaryCoverDisplacement432 := Fin 4→ℤ

/-- Actual numbered root/last-slot splitting for the complete
three- or four-leg lifted stationary coefficient. The final
coordinate is the literal anchor; no shortest lift or torus choice. -/
def actualStationaryCoverAnchorSplit432 (k:ℕ):
    (Fin (k+1)→ActualStationaryCoverDisplacement432) ≃
      (Fin k→ActualStationaryCoverDisplacement432)×ActualStationaryCoverDisplacement432 where
  toFun z:=(fun j=>z j.castSucc-z (Fin.last k),z (Fin.last k))
  invFun p:=Fin.lastCases p.2 (fun j=>p.1 j+p.2)
  left_inv z:=by
    funext j
    refine Fin.lastCases ?_ (fun i=> ?_) j
    · simp
    · simp
  right_inv p:=by
    apply Prod.ext
    · funext j
      simp
    · simp

/-- Exact relative physical endpoint identity. This is the
literal arithmetic used to recenter the signed actual row-root
coefficient on its last external occurrence. -/
theorem actualStationaryCoverAnchorEndpoint432 (k:ℕ)
    (u:ActualStationaryCoverDisplacement432)
    (z:Fin (k+1)→ActualStationaryCoverDisplacement432)(j:Fin k):
    u+z j.castSucc =
      (u+(actualStationaryCoverAnchorSplit432 k z).2) +
        (actualStationaryCoverAnchorSplit432 k z).1 j:=by
  change u+z j.castSucc = (u+z (Fin.last k))+(z j.castSucc-z (Fin.last k))
  abel

/-- The genuine anchor endpoint itself remains unchanged. -/
theorem actualStationaryCoverAnchorLast432 (k:ℕ)
    (u:ActualStationaryCoverDisplacement432)
    (z:Fin (k+1)→ActualStationaryCoverDisplacement432):
    u+z (Fin.last k)=u+(actualStationaryCoverAnchorSplit432 k z).2:=rfl

/-- The same exact recentering after periodization into the
actual positive stored output site type Fin 4 → ZMod M.
No gauge AP signs enter these scalar gauge coordinates. -/
theorem actualStationaryCoverAnchorPeriodic432 (m k:ℕ)
    (u:Fin 4→ZMod m)
    (z:Fin (k+1)→ActualStationaryCoverDisplacement432)(j:Fin k):
    (fun μ=>u μ+(z j.castSucc μ:ZMod m)) =
      (fun μ=>u μ+((actualStationaryCoverAnchorSplit432 k z).2 μ:ZMod m)+
        ((actualStationaryCoverAnchorSplit432 k z).1 j μ:ZMod m)):=by
  funext μ
  change u μ+(z j.castSucc μ:ZMod m)=
    u μ+(z (Fin.last k) μ:ZMod m)+
      ((z j.castSucc μ-z (Fin.last k) μ:ℤ):ZMod m)
  rw [Int.cast_sub]
  abel

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualStationaryCoverAnchorSplit432
#print axioms Step17Source.Occupied.Marked.actualStationaryCoverAnchorEndpoint432
#print axioms Step17Source.Occupied.Marked.actualStationaryCoverAnchorLast432
#print axioms Step17Source.Occupied.Marked.actualStationaryCoverAnchorPeriodic432
