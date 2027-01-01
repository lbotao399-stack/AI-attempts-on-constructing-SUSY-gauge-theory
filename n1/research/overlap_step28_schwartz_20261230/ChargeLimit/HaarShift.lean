import ChargeLimit.HaarParam

/-! Left translation in the actual product chart and its ambient real derivative. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.LocalHaar

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open Tree (Vec Mat)
open Chart (link)
open Chart.Coordinates (log ambient)
variable {x y : Links E} {u v : Space E} {a b d : ℝ}

open scoped ContDiff

def entry (x : Links E) : Env E := fun e => (x e).val

def extend (x : Env E) (u : Space E) : Space E := fun e =>
  ambient (x e * (link (u e)).val)

def shift (x : Links E) (u : Space E) : Space E := get (x⁻¹ * put u)

def jac (x : Links E) (u : Space E) := |(fderiv ℝ (shift x) u).det|

omit [Fintype E] in
lemma ambient_eq (x : Links E) : shift x = extend (entry x⁻¹) := rfl

lemma smooth (E : Type) [Fintype E] :
    ContDiffAt ℝ ω (Function.uncurry (extend (E:=E))) (1,0) := by
  refine contDiffAt_pi.mpr fun e => ?_
  have h : ContDiff ℝ ω (fun p : Env E × Space E => p.1 e * (link (p.2 e)).val) :=
    ((contDiff_apply ℝ _ e).comp contDiff_fst).mul
      ((Chart.Bounds.links_all ω).comp ((contDiff_apply ℝ _ e).comp contDiff_snd))
  have hm : ContDiffAt ℝ ω ambient ((1:Env E) e * (link ((0:Space E) e)).val) := by
    simpa using Chart.Coordinates.ambient_smooth
  exact hm.comp (1,0) h.contDiffAt

lemma transform (E : Type) [Fintype E] :
    Continuous (fun p : Links E × Space E => (entry p.1⁻¹,p.2)) := by
  have h : Continuous (entry (E:=E)) :=
    continuous_pi fun e => continuous_subtype_val.comp (continuous_apply e)
  exact (h.comp continuous_fst.inv).prodMk continuous_snd

end ChargeLimit.LocalHaar
