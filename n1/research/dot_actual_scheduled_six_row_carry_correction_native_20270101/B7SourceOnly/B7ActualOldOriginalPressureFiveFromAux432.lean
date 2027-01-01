import B7ActualOldVacuumTwistFromAuxDifference432
import PressureRatio.Inputs

/-! Direct original current root receiver, no model lattice substitution.
The actual auxiliary plane values and two scalar removal estimates must
come from the genuine original same physical A/P source. -/
noncomputable section
open Filter Topology Set MeasureTheory
open LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift
open VacuumShare
namespace B7ActualOldWinding
variable {F:CouplingFamily}(S:Disk F)

def normalizedA (δ:ℝ)(i N:ℕ):ℝ:=Real.exp (-S.w δ i N)*ZA F δ i N
def normalizedP (δ:ℝ)(i N:ℕ):ℝ:=Real.exp (-S.w δ i N)*ZP F δ i N

def AuxiliaryRead (Naux:ℝ→ℕ→ℕ→ℂ)(uAux:ℝ→ℕ→ℕ→ℂ)
    (δ:ℝ)(i N:ℕ):ℂ:=Complex.exp (-uAux δ i N)*Naux δ i N

theorem actual_original_TwistBound
    (NAux PAux uAux:ℝ→ℕ→ℕ→ℂ)
    (hGram:∀i δ,δ∈F.I→∀N,‖PAux δ i N‖≤‖NAux δ i N‖)
    (hA:∀i δ,δ∈F.I→
      Tendsto (fun N=>‖(normalizedA S δ i N:ℂ)-AuxiliaryRead NAux uAux δ i N‖) atTop (𝓝 0))
    (hP:∀i δ,δ∈F.I→
      Tendsto (fun N=>‖(normalizedP S δ i N:ℂ)-AuxiliaryRead PAux uAux δ i N‖) atTop (𝓝 0)):
    TwistBound S :=by
  intro i δ hδ ε hε
  have hb:∀N,0≤normalizedA S δ i N:=fun N=>
    mul_nonneg (Real.exp_pos _).le (ZA_eq F δ i N).1.le
  have hAux:∀N,‖AuxiliaryRead PAux uAux δ i N‖≤‖AuxiliaryRead NAux uAux δ i N‖:=by
    intro N
    simp only [AuxiliaryRead,norm_mul]
    exact mul_le_mul_of_nonneg_left (hGram i δ hδ N) (norm_nonneg _)
  exact actual_twist_numeric (normalizedA S δ i) (normalizedP S δ i)
    (AuxiliaryRead NAux uAux δ i) (AuxiliaryRead PAux uAux δ i)
    hb hAux (hA i δ hδ) (hP i δ hδ) ε hε

/-- Original current FiveAt receiver, with the exact same unit weights
for Comparison and AtScaleSign after the actual TwistBound. No independent
model or chosen scalar. Remaining size/floor/shift/sign are actual leaves. -/
theorem actual_original_PressureFive_from_aux
    {j l K:ℕ}{C:ℝ}(lat:Lattices F j l)(hK:0<K)(hC:0<C)
    (width:F.lo+4*C≤F.hi)
    (size:PartitionSize S)(floor:LateFloor S (l*K))(shift:Narrow F l K C)
    (sign:EnergyNonneg S)
    (NAux PAux uAux:ℝ→ℕ→ℕ→ℂ)
    (hGram:∀i δ,δ∈F.I→∀N,‖PAux δ i N‖≤‖NAux δ i N‖)
    (hA:∀i δ,δ∈F.I→
      Tendsto (fun N=>‖(normalizedA S δ i N:ℂ)-AuxiliaryRead NAux uAux δ i N‖) atTop (𝓝 0))
    (hP:∀i δ,δ∈F.I→
      Tendsto (fun N=>‖(normalizedP S δ i N:ℂ)-AuxiliaryRead PAux uAux δ i N‖) atTop (𝓝 0)):
    PressureRatio.PressureFive S l K C := by
  have twist:=actual_original_TwistBound S NAux PAux uAux hGram hA hP
  exact PressureRatio.of_share
    ⟨size,visible_of_twist size twist floor hC width,floor,shift,
      weighted (Nat.mul_pos lat.pos hK) width sign⟩

end B7ActualOldWinding
