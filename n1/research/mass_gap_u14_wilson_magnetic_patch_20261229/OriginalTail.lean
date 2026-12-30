import WilsonPatch.Excision

/-!
# Finite uniform excision of all configurations below the Wilson energy threshold
-/
noncomputable section
namespace XuGap.MagneticGrid.WilsonPatch
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1550000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 190000
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 (Config Site Link linkMeasure)
open XuGap.ActualNativePhysicalSignMatrix (FullIndex)
variable {S : MagneticScales}
local instance (a : Micro S) : NeZero a.side := ⟨(micro_side a).ne'⟩
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
variable {b : Micro S} {n M : ℕ} [NeZero n] {p : PatchChoice} {K D B β r t : ℝ}
open Real (exp log)



open XuGap.MagneticMixedDerivatives947 (MagCoord)
open XuGap.MagneticFock947
variable {f g : MagCoord → ℝ} {s : Set (Config b.side)}

def markedLeft (p : PatchChoice) := unitProbe (3^p.j) 0
def markedRight (p : PatchChoice) := unitProbe (3^p.j) Real.pi

def originalValues (p : PatchChoice) (b : Micro S) (f g : MagCoord → ℝ) :=
  (normalizedMass b (markedLeft p) (markedRight p), normalizedMass b f g)

def outsideValues (p : PatchChoice) (b : Micro S) (f g : MagCoord → ℝ)
    (s : Set (Config b.side)) :=
  (retained b (markedLeft p) (markedRight p) s, retained b f g s)

theorem both_errors (e : Even b.side) (m : MeasurableSet s) (a : negligible p b s)
    (z : 0 < b.vac.integral) (x : unitTest (testAt b.side f)) (y : unitTest (testAt b.side g)) :
    ‖outsideValues p b f g s - originalValues p b f g‖ ≤
      4*exp (-(b.side:ℝ)^4) * ‖originalValues p b f g‖ := by
  have l : 0 ≤ b.quotient (3^p.j) :=
    div_nonneg (integral_nonneg (density_nonneg _)) z.le
  have r : ‖normalizedMass b (markedLeft p) (markedRight p)‖ = b.quotient (3^p.j) := by
    rw [markedLeft,markedRight,normalized_probes b e,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg l]
  have q (t : ℝ) : unitTest (testAt b.side (unitProbe (3^p.j) t)) := by
    rw [show testAt b.side (unitProbe (3^p.j) t) = gridProbe b.side t (3^p.j) from
      funext (fun x => (at_site x t _).symm)]
    exact probe_unit _ _ _
  have i := remove_sources (f:=markedLeft p) (g:=markedRight p) e m a z (q 0) (q Real.pi)
  have j := remove_sources e m a z x y
  let E := exp (-(b.side:ℝ)^4)
  have u : 0 ≤ E := (Real.exp_pos _).le
  rw [outsideValues,originalValues,Prod.norm_def,Prod.norm_def]
  dsimp only [Prod.fst_sub,Prod.snd_sub]
  rw [r] at i ⊢
  have c := mul_le_mul_of_nonneg_left
    (le_max_left (b.quotient (3^p.j)) ‖normalizedMass b f g‖) u
  have d := mul_le_mul_of_nonneg_left
    (le_max_right (b.quotient (3^p.j)) ‖normalizedMass b f g‖) u
  unfold E at c d
  exact max_le (by linarith only [c,i]) (by linarith only [c,d,j])

#print axioms XuGap.MagneticGrid.WilsonPatch.markedLeft
#print axioms XuGap.MagneticGrid.WilsonPatch.markedRight
#print axioms XuGap.MagneticGrid.WilsonPatch.originalValues
#print axioms XuGap.MagneticGrid.WilsonPatch.outsideValues
#print axioms XuGap.MagneticGrid.WilsonPatch.both_errors

end XuGap.MagneticGrid.WilsonPatch
