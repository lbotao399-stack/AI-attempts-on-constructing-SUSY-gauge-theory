import PhysicalSector.WavePower
import PhysicalSector.ScaleJets

/-! Real-linear projections commute with the ordered spatial derivatives.
A finite wave has the exact exponential jet through its truncation degree. -/
noncomputable section
open LatticeGap
open scoped ContDiff
namespace PhysicalSector

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem project_partial (L : ℂ →L[ℝ] E) {f : R4 → ℂ} (hf : ContDiff ℝ ∞ f)
    (i : Fin 4) : partialD i (fun x => L (f x)) = fun x => L (partialD i f x) := by
  funext x
  change fderiv ℝ (L ∘ f) x _ = _
  rw [fderiv_comp x L.differentiableAt (hf.differentiable (by simp) x), L.fderiv]
  rfl

theorem wave_projection (L : ℂ →L[ℝ] (Fin 3 → ℂ)) (p : Fin 4 → ℂ)
    (ds : List (Fin 4)) (n : ℕ) (hn : ds.length ≤ n) :
    plainJet ds (fun x => L (wave p n x)) =
      fun x => L ((ds.map p).prod * wave p (n - ds.length) x) := by
  induction ds with
  | nil => simp [plainJet]
  | cons i ds ih =>
    have h : ds.length ≤ n := by simp only [List.length_cons] at hn; omega
    change partialD i (plainJet ds (fun x => L (wave p n x))) = _
    have he : n - ds.length = n - (ds.length+1) + 1 := by
      simp only [List.length_cons] at hn
      omega
    rw [ih h, he]
    let T : ℂ →L[ℝ] (Fin 3 → ℂ) := L.comp ((ds.map p).prod • ContinuousLinearMap.id ℝ ℂ)
    change partialD i (fun x => T (wave p (n-(ds.length+1)+1) x)) = _
    rw [project_partial T (wave_smooth _ _), wave_derivative]
    funext x
    simp only [T, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul, List.map_cons, List.prod_cons,
      List.length_cons, ← mul_assoc, mul_comm (ds.map p).prod (p i)]

theorem wave_jet (L : ℂ →L[ℝ] (Fin 3 → ℂ)) (p : Fin 4 → ℂ)
    (ds : List (Fin 4)) (n : ℕ) (hn : ds.length ≤ n) :
    plainJet ds (fun x => L (wave p n x)) 0 = L ((ds.map p).prod) := by
  simp only [wave_projection L p ds n hn, wave_origin, mul_one]

def project_component (a : Fin 3) (L : ℂ →L[ℝ] ℝ) : ℂ →L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearMap.pi fun b => if b = a then L else 0

def complex_component (a : Fin 3) (c : ℂ) : ℂ →L[ℝ] (Fin 3 → ℂ) :=
  ContinuousLinearMap.pi fun b => if b = a then c • ContinuousLinearMap.id ℝ ℂ else 0

theorem project_component_apply (a b : Fin 3) (L : ℂ →L[ℝ] ℝ) (z : ℂ) :
    project_component a L z b = if b = a then L z else 0 := by
  by_cases h : b = a <;> simp [project_component, h]

theorem complex_component_apply (a b : Fin 3) (c z : ℂ) :
    complex_component a c z b = if b = a then c * z else 0 := by
  by_cases h : b = a <;> simp [complex_component, h]

#print axioms PhysicalSector.project_partial
#print axioms PhysicalSector.wave_projection
#print axioms PhysicalSector.wave_jet
#print axioms PhysicalSector.project_component
#print axioms PhysicalSector.complex_component
#print axioms PhysicalSector.project_component_apply
#print axioms PhysicalSector.complex_component_apply
end PhysicalSector
