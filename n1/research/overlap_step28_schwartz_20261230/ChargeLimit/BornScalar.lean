import ChargeLimit.BornIdentity
import ChargeLimit.FreeSmear

/-! Derivatives in the second point of an ordered pair, with
all matrix entries available for testing. -/
noncomputable section
open Paper Matrix MeasureTheory Filter Set
open scoped Matrix.Norms.L2Operator ContDiff Topology
namespace ChargeLimit.Born
open Cube Tubes
variable {g : Test} {F : Field} {G : Space → Mat} {p : Space × Space}
variable {k l α b μ : Fin 4}

def sep : (Space × Space) →L[ℝ] Space :=
  ContinuousLinearMap.snd ℝ _ _ - ContinuousLinearMap.fst ℝ _ _

def entry (α b : Fin 4) : Mat →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun M => M α b
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }

def leg (μ : Fin 4) : Space × Space := (0,unit μ)

lemma sep_leg (μ : Fin 4) : sep (leg μ) = unit μ := sub_zero _

lemma sep_ne (h : Free.Probe g) (hp : p ∈ Free.region g) : sep p ≠ 0 :=
  sub_ne_zero.mpr (sub_ne_zero.mp (h.distance hp)).symm

def value (F : Space → Mat) (α b : Fin 4) (p : Space × Space) : ℂ :=
  entry α b (F (sep p))

lemma Diverges.regular (h : Diverges F G) (hp : sep p ≠ 0) (μ α b : Fin 4) :
    ContDiffAt ℝ 1 (value (F μ) α b) p :=
  (entry α b).contDiff.contDiffAt.comp p
    ((h.smooth μ (sep p) hp).comp p sep.contDiff.contDiffAt)

lemma Diverges.diff (h : Diverges F G) (hp : sep p ≠ 0) (μ α b : Fin 4) :
    fderiv ℝ (value (F μ) α b) p (leg μ) =
      entry α b (fderiv ℝ (F μ) (sep p) (unit μ)) := by
  have hd := (h.smooth μ (sep p) hp).differentiableAt (by simp)
  have hd' := ((entry α b).hasFDerivAt).comp p
    (hd.hasFDerivAt.comp p sep.hasFDerivAt)
  rw [show value (F μ) α b = entry α b ∘ F μ ∘ sep from rfl,hd'.fderiv,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,sep_leg]

lemma Diverges.read (h : Diverges F G) (hp : sep p ≠ 0) (α b : Fin 4) :
    ∑ μ, fderiv ℝ (value (F μ) α b) p (leg μ) = value G α b p := by
  simp only [h.diff hp,← map_sum,h.sum _ hp,value]

end ChargeLimit.Born
