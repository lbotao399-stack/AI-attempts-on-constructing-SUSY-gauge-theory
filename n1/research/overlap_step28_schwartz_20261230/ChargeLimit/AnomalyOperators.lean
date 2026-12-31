import ChargeLimit.AnomalyWave
import ChargeLimit.BilinearVector
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Coordinate multiplications and derivatives on the entire
Schwartz space, viewed as a real vector space. -/
noncomputable section
open Paper Filter LineDeriv
open scoped SchwartzMap Topology InnerProductSpace ContDiff
namespace ChargeLimit.Anomaly
open Physical
variable {R : QuantumTheory} {f g : Test} {i j k l : Fin 4}

abbrev EndTest := Module.End ℝ Test
def e (i : Fin 4) : X := EuclideanSpace.single i 1

def d (i : Fin 4) : EndTest :=
  (lineDerivOpCLM ℝ Test (e i) : Test →L[ℝ] Test).toLinearMap

def x (i : Fin 4) : EndTest :=
  (SchwartzMap.smulLeftCLM ℂ (EuclideanSpace.proj i : X →L[ℝ] ℝ)).toLinearMap

lemma d_cont (i : Fin 4) : Continuous (d i) :=
  (lineDerivOpCLM ℝ Test (e i) : Test →L[ℝ] Test).continuous

lemma x_cont (i : Fin 4) : Continuous (x i) :=
  (SchwartzMap.smulLeftCLM ℂ (EuclideanSpace.proj i : X →L[ℝ] ℝ)).continuous

lemma d_eq (i : Fin 4) (f : Test) (u : X) :
    d i f u = fderiv ℝ f u (e i) := rfl

lemma x_eq (i : Fin 4) (f : Test) (u : X) :
    x i f u = u i • f u :=
  SchwartzMap.smulLeftCLM_apply_apply
    (EuclideanSpace.proj i : X →L[ℝ] ℝ).hasTemperateGrowth f u

lemma xx (i j : Fin 4) : x i * x j = x j * x i := by
  apply LinearMap.ext
  intro f
  ext u
  simp only [Module.End.mul_apply,x_eq,smul_comm (u i) (u j)]

lemma dx (i j : Fin 4) : d i * x j = x j * d i + if i = j then 1 else 0 := by
  apply LinearMap.ext
  intro f
  ext u
  let π := (EuclideanSpace.proj j : X →L[ℝ] ℝ)
  have hx : (⇑(x j f)) = (⇑π) • (⇑f) := funext (x_eq j f)
  simp only [Module.End.mul_apply,LinearMap.add_apply,add_apply,x_eq,d_eq,hx]
  rw [fderiv_smul π.differentiableAt ((f.smooth 1).differentiable (by simp) u),π.fderiv]
  change u j • _ + e i j • f u = _
  by_cases he : i = j
  · subst j
    simp [e,EuclideanSpace.single]
  simp [e,EuclideanSpace.single,he]

end ChargeLimit.Anomaly
