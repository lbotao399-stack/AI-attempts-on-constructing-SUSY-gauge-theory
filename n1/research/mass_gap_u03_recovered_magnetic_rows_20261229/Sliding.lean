import Recovered.Variation

/-! Put the derivative on the translated source with its actual sign. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open MeasureTheory Filter Topology
open XuGap.MagneticMixedDerivatives947 (MagCoord)
variable {S : MagneticScales} {L : Micro S} {F : Boxes S} {I : ℕ → ℕ}
variable {f g : MagCoord → ℝ} {h w : C(PairBox,ℝ)} {k l : ℕ}
variable {R : ℕ → ℝ} {z₀ : SectorLimits F I}
variable {P : ∀ k, 0 < R k} (Z : ShellSelection P z₀)
open Metric
open scoped Classical
variable {D : Filter (ℕ × ℕ)} {x y z : MagCoord × MagCoord}
variable {m : ℕ} {p : PatchChoice}

open XuGap.MagneticFock947
open scoped ContDiff
local instance (b : Micro S) : NeZero b.side := ⟨(micro_side b).ne'⟩
variable {u : ℝ}


def travel (x y : MagCoord) (r : ℝ) := x + r • (y - x)
def slide (m : ℕ) (x y : MagCoord) (r : ℝ) := meshCell (m+3) (travel x y r)
def velocity (m : ℕ) (x y : MagCoord) (r : ℝ) (w : MagCoord) :=
  fderiv ℝ (meshCell (m+3) 0) (w-travel x y r) (x-y)

theorem translated (m : ℕ) (x y : MagCoord) (r : ℝ) (w : MagCoord) :
    slide m x y r w = meshCell (m+3) 0 (w-travel x y r) := by
  simp only [slide,meshCell,Pi.zero_apply,Pi.sub_apply,sub_zero]

theorem travel_cont (x y : MagCoord) : Continuous (travel x y) :=
  continuous_const.add (continuous_id.smul continuous_const)

theorem velocity_cont (m : ℕ) (x y w : MagCoord) :
    Continuous (fun r => velocity m x y r w) := by
  have d := (mesh_regular (by omega : 2 < m+3) 0).continuous_fderiv (by simp)
  exact (d.comp (continuous_const.sub (travel_cont x y))).clm_apply continuous_const

theorem slide_deriv (m : ℕ) (x y w : MagCoord) (r : ℝ) :
    HasDerivAt (fun u => slide m x y u w) (velocity m x y r w) r := by
  have a : HasDerivAt (fun u => w-travel x y u) (x-y) r := by
    simpa only [travel,one_smul,neg_sub] using
      ((((hasDerivAt_id' r).smul_const (y-x)).const_add x).const_sub w)
  have c := (mesh_regular (by omega : 2 < m+3) 0).differentiable (by simp)
  simp only [translated]
  exact (c _).hasFDerivAt.comp_hasDerivAt r a

#print axioms XuGap.MagneticGrid.Recovered.travel
#print axioms XuGap.MagneticGrid.Recovered.slide
#print axioms XuGap.MagneticGrid.Recovered.velocity
#print axioms XuGap.MagneticGrid.Recovered.translated
#print axioms XuGap.MagneticGrid.Recovered.travel_cont
#print axioms XuGap.MagneticGrid.Recovered.velocity_cont
#print axioms XuGap.MagneticGrid.Recovered.slide_deriv

end XuGap.MagneticGrid.Recovered
end
