import D4Bridge.StressDomain

/-! The adjoint relation survives the full tensor projection and the three Pauli contractions. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} {S : Superalgebra D}
    {V τ : Type*} [AddCommGroup V] [Module ℂ V] (F : PointMultiplet S V τ)

theorem measured_flip (κ : ℝ) {l : ℂ} (hl : l = Complex.I ∨ l = -Complex.I)
    (f : τ) (t : Bool) (u v : D) :
    tensorMap (braValue F f t u v) (F.tensor (fzStress F κ) κ l) =
    tensorMap (ketValue F f t u v) (hookFlip (F.tensor (fzStress F κ) κ l)) := by
  have g : conj l = -l := by rcases hl with rfl | rfl <;> simp
  have a : tensorMap (braValue F f t u v) (F.rightHook.stress (fzStress F κ)) =
      tensorMap (ketValue F f t u v)
        (F.leftHook.stress (fun x y => fzStress F κ x.swap y.swap)) := by
    funext x y z
    exact paired_derivative F x.1 x.2 (paired_stress F κ y z) f t u v
  have b : tensorMap (braValue F f t u v) F.rightHook.axial =
      tensorMap (ketValue F f t u v) F.leftHook.axial := by
    funext x y z
    exact paired_derivative F x.1 x.2
      (paired_derivative F y.1 y.2 (paired_current F z.1 z.2)) f t u v
  rw [PointMultiplet.tensor_left,PointMultiplet.tensor,PointMultiplet.rawTensor,
    hookProject_map,hookRaw_map,a,b,hookCoeff_real κ hl,g,hookProject_map,hookRaw_map]
  rfl

theorem paired_cartesian (κ : ℝ) {l : ℂ} (hl : l = Complex.I ∨ l = -Complex.I)
    (i j k : Fin 4) :
    pairedAt F (cartesian (F.tensor (fzStress F κ) κ l) i j k)
      (cartesian (F.tensor (fzStress F κ) κ l) i j k) := by
  intro f t u v
  let B := F.tensor (fzStress F κ) κ l
  have h (x y z : SpinSlot) :
      braValue F f t u v (B x.swap y.swap z.swap) = ketValue F f t u v (B x y z) := by
    change tensorMap (braValue F f t u v) (F.tensor (fzStress F κ) κ l) x.swap y.swap z.swap = _
    rw [measured_flip F κ hl]
    rfl
  change braValue F f t u v (cartesian B i j k) = ketValue F f t u v (cartesian B i j k)
  simp only [cartesian,pauliRead_star,pauliRead_map,h]

#print axioms XuGap.NativeSchwartz.measured_flip
#print axioms XuGap.NativeSchwartz.paired_cartesian
end XuGap.NativeSchwartz
