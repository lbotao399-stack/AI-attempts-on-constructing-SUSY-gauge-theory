import ChartKernel

/-!
# The two raw insertions as ordered operators before integration
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
variable {n : ℕ}
open Filter Topology MeasureTheory Real
open scoped ContDiff
open XuGap.MagneticMixedDerivatives947 (MagCoord)
variable {ρ : ℝ} {K : ℕ} {x y : MagCoord}
open XuGap.ActualFiniteSU2OverlapU01 (linkMeasure)
variable {S : MagneticScales} {b : Micro S}
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
local instance (a : Micro S) : NeZero a.side := ⟨(micro_side a).ne'⟩
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance

set_option synthInstance.maxHeartbeats 200000
open scoped Classical
def chiralPoint (i : RootColor n) : Module.End ℂ (State n) :=
  -((insertField (fieldUnit i 0)).comp (insertField (fieldUnit i 1)))

theorem chiral_apply (i : RootColor n) (u : State n) :
    chiralPoint i u = singleMass i u := (single_mass _ _).symm

def chiralSum (s : ℝ) (f : Site n → ℝ) : Module.End ℂ (State n) :=
  (s:ℂ) • ∑ i : RootColor n, (f i.1:ℂ) • chiralPoint i

theorem chiral_action (s : ℝ) (f : Site n → ℝ) (u : State n) :
    chiralSum s f u = (s:ℂ) • ∑ i : RootColor n, (f i.1:ℂ) • singleMass i u := by
  simp only [chiralSum,LinearMap.smul_apply,LinearMap.sum_apply,chiral_apply]

theorem chiral_two (s : ℝ) (f g : Site n → ℝ) (u t : State n) :
    ⟪u,chiralSum s f (chiralSum s g t)⟫_ℂ = barePair u t f g s := by
  simp only [barePair,chiral_action,←chiral_apply,map_smul,map_sum,inner_smul_right,
    inner_sum,mul_sum,sq]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem complex_piece [NeZero n] (U : Config n) (s : ℝ)
    (f g : MagCoord → ℝ) (a : ∀ x, 0 ≤ f x) (d : ∀ x, 0 ≤ g x) :
    ⟪plusKet n,chiralSum s (testAt n f) (chiralSum s (testAt n g) (fineKet U))⟫_ℂ =
      (pieceRead U s f g:ℂ) := by
  rw [chiral_two,pieceRead]
  obtain ⟨_,p,e⟩ := plus_choice n
  obtain ⟨_,q,h⟩ := fine_choice U
  rw [e,h]
  exact Complex.ext rfl ((bare_positive p q (fun x => a (unitSite x))
    (fun x => d (unitSite x)) s).2)

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.chiral_apply
#print axioms XuGap.MagneticGrid.chiral_action
#print axioms XuGap.MagneticGrid.chiral_two
#print axioms XuGap.MagneticGrid.complex_piece
