import SeaSquare.Lift

/-! Use the continuous turned line times the unassigned part of exactly one vacuum. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaSquare

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
open SeaTranslations
open SeaFilter
open SeaWidths hiding expansion
open SeaGeometry
open SeaZero
open SeaRatio
open SeaMoment
open SeaLocal
open SeaIsotropy
open SeaChiral
open SeaMeasured
open SeaFour
open OriginalMeasure.Occupied (fieldKet field_read blade)
open SeaRoster
variable {n k d : ℕ} [NeZero n] {U : Config n} {β x y t : ℝ}
variable (a : gaugeDensity β U ≠ 0) (ax : Active β U x)
def ray (m : ℝ) (f g : Row n) (c e : Colour U) : ℂ :=
  if c = e then turn U f (opposite g) c m else 0

include ax in
theorem ray_eq (f g : Row n) (c e : Colour U) :
    ray x f g c e = ((root c x:ℂ) * (root e x:ℂ)) * kernelEntry x f g c e := by
  by_cases h : c = e
  · subst e
    rw [ray,kernelEntry,if_pos rfl,if_pos rfl,← Complex.ofReal_mul,← sq,root_sq,
      turn_eq c.property f _ ax,inverse_partner]
  simp [ray,kernelEntry,h]

include a in
theorem ray_cont (f g : Row n) (c e : Colour U) :
    Continuous (fun m => ray m f g c e) := by
  by_cases h : c = e
  · simpa only [ray,if_pos h] using turn_cont a c.property f (opposite g)
  simp only [ray,if_neg h]
  exact continuous_const

def rays (f : Fin (2*d) → Row n) (p : Profile U (2*d)) (m : ℝ) :=
  expansion (ray m) d f p

include a in
theorem rays_cont (j : ℕ) (f : Fin (2*j) → Row n) (p : Profile U (2*j)) :
    Continuous (rays f p) := by
  unfold rays
  induction j with
  | zero => simp only [expansion]; exact continuous_const
  | succ j ih =>
    simp only [expansion]
    refine Continuous.sub ((ray_cont a _ _ _ _).mul (ih _ _)) ?_
    exact continuous_finset_sum _ (fun _ _ => (ray_cont a _ _ _ _).mul (ih _ _))

include ax in
theorem interior_ray (f : Fin (2*d) → Row n) (p : Profile U (2*d))
    (h : Fits p) (hx : 0 ≤ (vacuum U x).re) :
    packet f p x = (spare p x : ℂ) * rays f p x := by
  have v := expansion_scale (D:=ray (U:=U) x) (B:=kernelEntry x)
    (fun e : Colour U => (root e x : ℂ)) (ray_eq ax) d f p
  have r := congrArg Complex.ofReal (factor ax p h hx)
  rw [real_vacuum U ax.1,toll,Complex.ofReal_mul,Complex.ofReal_prod] at r
  rw [packet_eq ax,rays,v,← mul_assoc,r]

#print axioms XuGap.SeaSquare.ray
#print axioms XuGap.SeaSquare.ray_eq
#print axioms XuGap.SeaSquare.ray_cont
#print axioms XuGap.SeaSquare.rays
#print axioms XuGap.SeaSquare.rays_cont
#print axioms XuGap.SeaSquare.interior_ray

end XuGap.SeaSquare
