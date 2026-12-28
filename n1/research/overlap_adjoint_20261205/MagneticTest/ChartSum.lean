import ChartReading

/-!
# The finite identity with the original spin, color order and shared gauge history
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

variable [NeZero n] {ι : Type} (U : Config n) (c : ℝ)

theorem piece_left (s : Finset ι) (f : ι → MagCoord → ℝ) (g : MagCoord → ℝ) :
    pieceRead U c (fun x => ∑ i ∈ s, f i x) g = ∑ i ∈ s, pieceRead U c (f i) g := by
  simp only [pieceRead,barePair,testAt,Complex.ofReal_sum,←Complex.re_sum,←mul_sum]
  congr 2
  rw [sum_comm (s:=s)]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm (s:=s)]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_mul,sum_mul]

theorem piece_right (s : Finset ι) (f : MagCoord → ℝ) (g : ι → MagCoord → ℝ) :
    pieceRead U c f (fun x => ∑ i ∈ s, g i x) = ∑ i ∈ s, pieceRead U c f (g i) := by
  simp only [pieceRead,barePair,testAt,Complex.ofReal_sum,←Complex.re_sum,←mul_sum]
  congr 2
  rw [sum_comm (s:=s)]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm (s:=s)]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_sum,sum_mul]

theorem pair_decomposition (a : Cover ρ) (K : ℕ) :
    doubleRead K c U = ∑ x ∈ a.centers, ∑ y ∈ a.centers,
      pieceRead U c (a.localProbe K 0 x) (a.localProbe K π y) := by
  rw [←piece_matches]
  have e (t : ℝ) : unitProbe K t = fun z => ∑ i ∈ a.centers, a.localProbe K t i z :=
    funext fun z => (local_sum a K t z).symm
  rw [e 0,e π,piece_left]
  exact sum_congr rfl fun _ _ => piece_right _ _ _ _ _

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.piece_left
#print axioms XuGap.MagneticGrid.piece_right
#print axioms XuGap.MagneticGrid.pair_decomposition
