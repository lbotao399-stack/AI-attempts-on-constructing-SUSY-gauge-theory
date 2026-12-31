import ChargeLimit.AnchorDilation
import ChargeLimit.AnchorKernel

/-! The homogeneous part is computed by evaluating the same reading at zero. The scaling identity holds without any positivity hypothesis on the approximating data. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.Stability
open Physical GNS Ordered OneField
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {u x : Fit}

open Realization
variable {T : QuantumTheory} {B : TestFamily} {m m' : Word → ℂ}

namespace Port
variable (p : Port B) (W : SectorBase T) (V : Kinematics T)

lemma div_scale (m : Word → ℂ) (x : Fit) (r : ℝ) :
    atFit m (p.probe 0) (r • x) = (r:ℂ)^2 * atFit m (p.probe 0) x := by
  change (GNS.square m (p.flux ((r • x) 0) ((r • x) 1)):ℂ) =
    (r:ℂ)^2 * (GNS.square m (p.flux (x 0) (x 1)):ℂ)
  rw [flux_scale,square_scale,Complex.ofReal_mul,Complex.ofReal_pow]

lemma single_scale (m : Word → ℂ) (x : Fit) (r : ℝ) :
    atFit m (p.probe 1) (r • x) = (r:ℂ)^2 * atFit m (p.probe 1) x := by
  change (GNS.square m (transformed p (r • x)):ℂ) =
    (r:ℂ)^2 * (GNS.square m (transformed p x):ℂ)
  rw [transformed_scale,square_scale,Complex.ofReal_mul,Complex.ofReal_pow]

def kinetic (m : Word → ℂ) (x : Fit) :=
  let e := p.a
  let v := actR (x 0) (x 1) e.2.2 e.1 (.bilinear true) e.2.1
  let u := actL (x 0) (x 1) e.2.2 e.1 (.bilinear true) e.2.1
  gram (entry m) v v + gram (entry m) u u

lemma kinetic_scale (m : Word → ℂ) (x : Fit) (r : ℝ) :
    p.kinetic m (r • x) = (r:ℂ)^2 * p.kinetic m x := by
  simp only [kinetic,actR_scale,actL_scale,gram_scale,mul_add]

lemma kinetic_eq (m : Word → ℂ) (x : Fit) :
    atFit m (p.probe 2) x = p.kinetic m x - p.driftAt m := by
  change comparison m p.both (x 0) (x 1) (x 2) 1 = _
  simp only [comparison,both,one_mul,kinetic,driftAt]

theorem dilation (m : Word → ℂ) (x : Fit) (r : ℝ) (i : Fin 3) :
    atFit m (p.probe i) (r • x) - atFit m (p.probe i) 0 =
      (r:ℂ)^2 * (atFit m (p.probe i) x - atFit m (p.probe i) 0) := by
  fin_cases i
  · have hd : atFit m (p.probe 0) 0 = 0 := by simpa using p.div_scale m x 0
    change atFit m (p.probe 0) (r • x) - atFit m (p.probe 0) 0 =
      (r:ℂ)^2 * (atFit m (p.probe 0) x - atFit m (p.probe 0) 0)
    rw [hd,sub_zero,sub_zero,p.div_scale]
  · have ha : atFit m (p.probe 1) 0 = 0 := by simpa using p.single_scale m x 0
    change atFit m (p.probe 1) (r • x) - atFit m (p.probe 1) 0 =
      (r:ℂ)^2 * (atFit m (p.probe 1) x - atFit m (p.probe 1) 0)
    rw [ha,sub_zero,sub_zero,p.single_scale]
  have he : p.kinetic m 0 = 0 := by simpa using p.kinetic_scale m x 0
  change atFit m (p.probe 2) (r • x) - atFit m (p.probe 2) 0 =
    (r:ℂ)^2 * (atFit m (p.probe 2) x - atFit m (p.probe 2) 0)
  simp only [p.kinetic_eq,p.kinetic_scale,he]
  ring

end Port

end ChargeLimit.Stability
