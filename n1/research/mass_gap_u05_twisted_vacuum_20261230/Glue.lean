import TwistedVacuum.Center

/-! Partial twists, their continuity and the cocycle for gauge changes. -/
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
variable {n : ℕ}


abbrev Axes := Finset (Fin 4)

def glue (S : Axes) (x : Site n) (μ : Fin 4) : MulAut SU2 :=
  if μ ∈ S ∧ (coord x μ).val + 1 = n then turn μ else 1

theorem no_glue {S : Axes} {μ : Fin 4} (hm : μ ∉ S) (x : Site n) :
    glue S x μ = 1 := if_neg fun e => hm e.1

theorem glue_plain {S : Axes} {μ : Fin 4} {x : Site n} (h : (coord x μ).val + 1 ≠ n) :
    glue S x μ = 1 := if_neg fun e => h e.2

theorem glue_cont (S : Axes) (x : Site n) (μ : Fin 4) :
    Continuous (glue S x μ : SU2 → SU2) := by
  unfold glue
  split
  · unfold turn
    change Continuous (fun u => Magnetic.omega μ * u * (Magnetic.omega μ)⁻¹)
    fun_prop
  · exact continuous_id

theorem glue_comm (S : Axes) (x : Site n) (μ ν : Fin 4) (u : SU2) :
    glue S x μ (glue S x ν u) = glue S x ν (glue S x μ u) := by
  change (glue S x μ * glue S x ν) u = (glue S x ν * glue S x μ) u
  unfold glue
  split <;> split <;> simp only [turn_comm μ ν,one_mul,mul_one]

theorem glue_other [NeZero n] (S : Axes) (x : Site n) {μ ν : Fin 4} (h : μ ≠ ν) :
    glue S (advance x μ) ν = glue S x ν := by
  simp only [glue, advance_coord_other x μ ν h]

theorem glue_full (x : Site n) (μ : Fin 4) :
    glue Finset.univ x μ = MulAut.conj (step x μ) := by
  simp only [glue,step,Finset.mem_univ,true_and,turn]
  split <;> simp

theorem glue_empty (x : Site n) (μ : Fin 4) : glue ∅ x μ = 1 :=
  no_glue (by simp) x

#print axioms TwistedVacuum.Axes
#print axioms TwistedVacuum.glue
#print axioms TwistedVacuum.no_glue
#print axioms TwistedVacuum.glue_plain
#print axioms TwistedVacuum.glue_cont
#print axioms TwistedVacuum.glue_comm
#print axioms TwistedVacuum.glue_other
#print axioms TwistedVacuum.glue_full
#print axioms TwistedVacuum.glue_empty

end TwistedVacuum
end
