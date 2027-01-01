import B7ActualOldNativeDoubledRelativeTreeGauge432
import B7ActualOldNativeSameRawUndividedFiber432

/-! Exact finite original raw coordinate split into the literal proof-tree
edge variables and all non-tree edges, followed by the SAME gauge skew. -/
noncomputable section
namespace B7ActualOldNativeDoubledNode
open XuGap.ActualFiniteSU2OverlapU01 MeasureTheory
open B7ActualOldRelativeGaugeFiber
variable {n:ℕ} [NeZero n] [n.AtLeastTwo]

abbrev TreeEdge (n:ℕ) := {e:Link (2*n)//rawTree e}
abbrev FreeEdge (n:ℕ) := {e:Link (2*n)//¬rawTree e}
local instance : Fintype (TreeEdge n) := Fintype.ofFinite _
local instance : Fintype (FreeEdge n) := Fintype.ofFinite _
local instance : Measure.IsMulRightInvariant gaugeHaar := old_haar_right

def treeFreePartition : TreeEdge n⊕FreeEdge n≃Link (2*n) := by
  classical
  exact Equiv.sumCompl rawTree

def fillTree (t:TreeEdge n→SU2) : Config (2*n):=by
  classical
  exact fun e=>if h:rawTree e then t ⟨e,h⟩ else 1

theorem relativeGaugeFuel_congr (U V:Config (2*n))
    (h:∀e,rawTree e→U e=V e)(k:ℕ)(z:Site (2*n)):
    relativeGaugeFuel U k z=relativeGaugeFuel V k z:=by
  induction k generalizing z with
  | zero=>rfl
  | succ k ih=>
    simp only [relativeGaugeFuel]
    split
    · next hh=>rw [ih,h _ (treeDir_is_tree _ hh)]
    · rfl

theorem relativeGaugeAt_treeRead (U:Config (2*n))(z:Site (2*n)):
    relativeGaugeAt U z=relativeGaugeAt (fillTree (fun e=>U e.1)) z:=by
  unfold relativeGaugeAt
  apply relativeGaugeFuel_congr
  intro e he
  simp [fillTree,he]

theorem fillTree_meas (e:Link (2*n)):
    Measurable (fun t:TreeEdge n→SU2=>fillTree t e):=by
  classical
  by_cases h:rawTree e
  · simpa [fillTree,h] using measurable_pi_apply (⟨e,h⟩:TreeEdge n)
  · simp [fillTree,h]

theorem relativeGaugeFuel_meas (k:ℕ)(z:Site (2*n)):
    Measurable (fun t:TreeEdge n→SU2=>relativeGaugeFuel (fillTree t) k z):=by
  induction k generalizing z with
  | zero=>simp [relativeGaugeFuel]
  | succ k ih=>
    by_cases h:(Missing z).Nonempty
    · simp only [relativeGaugeFuel,dif_pos h]
      exact (ih _).mul ((fillTree_meas (z,treeDir z h)).inv)
    · simp [relativeGaugeFuel,h]

theorem relativeGaugeAt_meas (z:Site (2*n)):
    Measurable (fun t:TreeEdge n→SU2=>relativeGaugeAt (fillTree t) z):=
  relativeGaugeFuel_meas _ _

def leftTreeGauge (t:TreeEdge n→SU2) : FreeEdge n→SU2 :=
  fun e=>relativeGaugeAt (fillTree t) e.1.1
def rightTreeGauge (t:TreeEdge n→SU2) : FreeEdge n→SU2 :=
  fun e=>(relativeGaugeAt (fillTree t) (advance e.1.1 e.1.2))⁻¹

theorem leftTreeGauge_meas : Measurable (leftTreeGauge (n:=n)):=
  measurable_pi_lambda _ (fun e=>relativeGaugeAt_meas e.1.1)
theorem rightTreeGauge_meas : Measurable (rightTreeGauge (n:=n)):=
  measurable_pi_lambda _ (fun e=>(relativeGaugeAt_meas (advance e.1.1 e.1.2)).inv)

abbrev treeMeasure : Measure (TreeEdge n→SU2) :=
  Measure.pi (fun _=>gaugeHaar)
abbrev freeMeasure : Measure (FreeEdge n→SU2) :=
  Measure.pi (fun _=>gaugeHaar)

local instance : IsProbabilityMeasure (treeMeasure (n:=n)):=by unfold treeMeasure; infer_instance
local instance : IsProbabilityMeasure (freeMeasure (n:=n)):=by unfold freeMeasure; infer_instance

def treeGaugeCoordinates : Config (2*n) ≃ᵐ (TreeEdge n→SU2)×(FreeEdge n→SU2) :=
   ((MeasurableEquiv.piCongrLeft (fun _ : Link (2*n)=>SU2) treeFreePartition).symm.trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : TreeEdge n⊕FreeEdge n=>SU2))).trans
    (relativeGaugeEquiv leftTreeGauge rightTreeGauge leftTreeGauge_meas rightTreeGauge_meas)

theorem actual_tree_gauge_measure :
    MeasurePreserving (treeGaugeCoordinates (n:=n)) (linkMeasure (2*n))
      ((treeMeasure (n:=n)).prod freeMeasure) := by
  have h0 := (measurePreserving_piCongrLeft (fun _ : Link (2*n)=>gaugeHaar) (treeFreePartition (n:=n))).symm
    (MeasurableEquiv.piCongrLeft (fun _ : Link (2*n)=>SU2) treeFreePartition)
  have h1:=measurePreserving_sumPiEquivProdPi (fun _ : TreeEdge n⊕FreeEdge n=>gaugeHaar)
  have h2:=relative_gauge_measure (treeMeasure (n:=n)) (freeMeasure (n:=n))
      leftTreeGauge rightTreeGauge leftTreeGauge_meas rightTreeGauge_meas
  convert h2.comp (h1.comp h0) using 1 <;> rfl

theorem treeGaugeCoordinates_first (U:Config (2*n))(e:TreeEdge n):
    (treeGaugeCoordinates U).1 e=U e.1:=rfl

theorem treeGaugeCoordinates_second (U:Config (2*n))(e:FreeEdge n):
    (treeGaugeCoordinates U).2 e=relativeGaugeField U e.1:=by
  change relativeGaugeAt (fillTree (fun e=>U e.1)) e.1.1*U e.1*
    (relativeGaugeAt (fillTree (fun e=>U e.1)) (advance e.1.1 e.1.2))⁻¹=_
  rw [←relativeGaugeAt_treeRead U,←relativeGaugeAt_treeRead U]
  rfl

end B7ActualOldNativeDoubledNode
