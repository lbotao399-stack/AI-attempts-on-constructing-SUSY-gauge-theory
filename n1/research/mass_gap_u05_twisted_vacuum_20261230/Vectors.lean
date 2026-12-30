import TwistedVacuum.CrossPhase

/-! Boundary channels with their supports and weights on the entire lower one-particle space. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeContinuityU01
open scoped ComplexConjugate
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualMicroscopicRowsU01 XuGap.ActualU1WilsonFrameU01
open LatticeGap LatticeDag.Periodic
open XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix Matrix.L2OpNorm

open XuGap.ActualU1BlockShiftU01
variable {n : ℕ} {a : Fin 4}

abbrev ColorChannel (n : ℕ) (a : Fin 4) := Bool × Mode n a

def onCut (k : Bool) (x : Lower n a) : Bool :=
  if k then decide (last a (reflect a x.val)) else decide (middle a x.val)

def edgeVector (v : ColorChannel n a) (i : Mode n a) : ℂ :=
  if v.2.1 = i.1 ∧ onCut v.1 i.1 then columnMap a v.1 i.2 v.2.2 else 0

def edgeSign (S : Axes) (v : ColorChannel n a) : ℝ :=
  seamCoeff S a v.1 v.2.2.2

def gramEntry {P J : Type} [Fintype J] (s : J → ℝ) (v : J → P → ℂ) (i j : P) : ℂ :=
  ∑ l, (s l : ℂ) * v l i * conj (v l j)

theorem gram_adjoint {P J : Type} [Fintype J] (s : J → ℝ) (v : J → P → ℂ) (i j : P) :
    conj (gramEntry s v j i) = gramEntry s v i j := by
  simp only [gramEntry,map_sum,map_mul,Complex.conj_ofReal,starRingEnd_self_apply]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem collapse (S : Axes) (k : Bool) (i j : Mode n a) :
    (∑ u : Mode n a, (edgeSign S (k,u) : ℂ) * edgeVector (k,u) i * conj (edgeVector (k,u) j)) =
      if j.1.val = i.1.val ∧ onCut k i.1 then boundaryGram S a k i.2 j.2 else 0 := by
  rw [Fintype.sum_prod_type,Finset.sum_eq_single i.1]
  · by_cases he : j.1 = i.1
    · rw [he]
      by_cases e : onCut k i.1 = true <;>
        simp [edgeSign,edgeVector,e,he,boundary_sum]
    · have hv : j.1.val ≠ i.1.val := fun h => he (Subtype.ext h)
      simp [edgeVector,Ne.symm he,hv]
  · intro b _ h
    simp [edgeVector,h]
  · simp

theorem edge_gram (S : Axes) (i j : Mode n a) :
    gramEntry (edgeSign S) edgeVector i j =
      (if j.1.val = i.1.val ∧ last a (reflect a i.1.val) then
          boundaryGram S a true i.2 j.2 else 0) +
        (if j.1.val = i.1.val ∧ middle a j.1.val then boundaryGram S a false i.2 j.2 else 0) := by
  rw [gramEntry,Fintype.sum_prod_type,Fintype.sum_bool,collapse,collapse]
  by_cases e : j.1.val = i.1.val <;> simp [onCut,e,add_comm]

#print axioms TwistedVacuum.ColorChannel
#print axioms TwistedVacuum.onCut
#print axioms TwistedVacuum.edgeVector
#print axioms TwistedVacuum.edgeSign
#print axioms TwistedVacuum.gramEntry
#print axioms TwistedVacuum.gram_adjoint
#print axioms TwistedVacuum.collapse
#print axioms TwistedVacuum.edge_gram

end TwistedVacuum
end
