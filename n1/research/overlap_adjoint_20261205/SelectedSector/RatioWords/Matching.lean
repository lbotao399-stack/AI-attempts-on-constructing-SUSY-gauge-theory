import RatioWords.Threshold
import RatioWords.Exponent

/-! The same selected rows supply (10.24), the active Gaussian law and the native signed expansion of its density ratio. -/
namespace XuGap.RatioWords
noncomputable section
open scoped BigOperators

open Step17Source.Occupied.Marked
open Matrix ActualPhysicalWindowResidual851
open Sprint19 ActualSelectedGramWindowBinding851
open ActualFiniteSU2OverlapU01
open PhysicalWindows (Coordinate roster radius absolute distance)
open ActiveLaw (Integrated exponent fill)
open WindowLog (mean energy Expansion)
open WindowJets (Family Spectral discrepancy)
open Filter Topology
open scoped Matrix.Norms.Operator
variable {l m : ℕ} [NeZero l] [NeZero m] {I R : Type} [Fintype R]
    (W : Windows I (Coordinate (l*m))) (Y : Rows (Coordinate (l*m)) R)
    {t r T ρ μ M : ℝ} (hr : 0 ≤ r)

def Matching (W : Windows I (Coordinate (l*m))) (Y : Rows (Coordinate (l*m)) R)
    (O : NativeWindowRoster (Coordinate (l*m))) : Prop :=
  let A := fullSelectedGram W Y
  let j := fullSelectedSource W Y
  let C := actualSymCovariance A O
  let w := mean A O j
  ∀ g, 0 < g → ∀ z : W.active → ℝ,
    let v := fill W.active z
    HasSum (block A O j W.active g z) ((v ⬝ᵥ ((C⁻¹-A) *ᵥ v) / 2 : ℝ) : ℂ) ∧
      (exponent W Y C w g z : ℂ) = ((-energy W Y w / g^2 : ℝ) : ℂ) +
        (line A O j W.active g z + ∑' n, block A O j W.active g z n)

theorem matching (e : Expansion W Y ρ μ M hr) :
    Integrated W Y (roster l m r hr) ∧ Matching W Y (roster l m r hr) := by
  refine ⟨ActiveLaw.integrated e,?_⟩
  obtain ⟨_,_,_,v,w,_⟩ := e
  have h := (v.trans w).trans_lt (show (1:ℝ)/2 < 1 by norm_num)
  exact fun _ hg z => ⟨convergence _ _ _ hg _ h z,exponent_eq W Y _ hg z⟩

end
end XuGap.RatioWords
#print axioms XuGap.RatioWords.Matching
#print axioms XuGap.RatioWords.matching
