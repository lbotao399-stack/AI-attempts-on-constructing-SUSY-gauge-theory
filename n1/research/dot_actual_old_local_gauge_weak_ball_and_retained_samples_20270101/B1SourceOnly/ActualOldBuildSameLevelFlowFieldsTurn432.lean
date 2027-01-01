import ActualOldBuildSameLevelFlowMap432
import LatticeDag.Ordered.Mean
import LevelRoot.Apply

/-! Construct the SAME ordered Fields witness o from the
actual released native LevelFlow emitted charts. Its zero-mass
mean is the actual ordered mean of that very R0. The other
physical contact/word/pressure and scale leaves are separate. -/
noncomputable section
open Filter Topology Set
open LatticeGap LatticeCharacter LatticeDag LatticeDag.Ordered
open LatticeDag.OneMap OrderedIndex ReadingFit WeightTurn
namespace LevelFlow
variable {P:Programme}
variable (s:Region)(C:∀d i N,s d i N→Chart d)
variable (hGood:∀d i N,∀h:s d i N,(C d i N h).good)
variable (B:Label→ₗ[ℂ]Raw)(hB:Lift B)
variable (Rlive:Renormalization P.tr)(zlive:ℕ→ℕ→Label→GoT.Test→ℂ)

theorem actualOldBuildPhysicalLevelFlowFields432
    (hRelease:Release s)
    (hCost:∀d v,PureWeight d v→∀γ l,∀ε>0,∃D:ℝ,∀i N,∀h:s d i N,
      ‖coeff l ((C d i N h).column v γ)‖≤
        D*P.tr.a N^(-ε-((d:ℝ)-2*γ.length-wordWeight l)/2)):
    ∃ o:Ordered.Fields P,
      o.R=Rlive ∧ o.z=zlive ∧ o.z0=meanO (atZero o.R0) ∧
      fam o.R0=combine (switched s (actualOldPhysicalChartColumns432 s C) B) ∧
      Supplied o.R0:=by
  obtain ⟨R,hR,hSup⟩:=actualOldBuildSameLevelFlowMap432
    (tr:=P.tr) s C hGood B hB hRelease hCost
  let o:Ordered.Fields P:=⟨Rlive,zlive,R,meanO (atZero R)⟩
  exact ⟨o,rfl,rfl,rfl,hR,hSup⟩

/-- The actual same ordered witness's exact turn interface,
without constructing a second aligned map. -/
theorem actualOldBuildPhysicalLevelFlowFields_turn432
    (hRelease:Release s)
    (hCost:∀d v,PureWeight d v→∀γ l,∀ε>0,∃D:ℝ,∀i N,∀h:s d i N,
      ‖coeff l ((C d i N h).column v γ)‖≤
        D*P.tr.a N^(-ε-((d:ℝ)-2*γ.length-wordWeight l)/2))
    (D:BoundsSplit.Notes P.tr):
    ∃ o:Ordered.Fields P,
      o.R=Rlive ∧ o.z=zlive ∧ o.z0=meanO (atZero o.R0) ∧
      fam o.R0=combine (switched s (actualOldPhysicalChartColumns432 s C) B) ∧
      Supplied o.R0 ∧ NullTwist.exteriorTest o.R0 D.G:=by
  obtain ⟨o,hR,hz,h0,hMap,hSup⟩:=actualOldBuildPhysicalLevelFlowFields432
    s C hGood B hB Rlive zlive hRelease hCost
  exact ⟨o,hR,hz,h0,hMap,hSup,hSup.exterior D.G⟩

end LevelFlow
