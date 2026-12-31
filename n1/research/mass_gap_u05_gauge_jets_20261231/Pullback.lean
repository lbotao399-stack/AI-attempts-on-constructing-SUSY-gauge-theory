import TensorJets.Brackets

/-! # Polynomial pullback of the gauge potential and spinors -/

noncomputable section
namespace TensorJets
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000

open Filter Topology Function LatticeGap
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.Symmetry
open scoped ContDiff
variable {n : ℕ} {P Q : Raw} {μ ν : Fin 4}
open LatticeDag TotalJets
variable {i j k l r a b : Fin 4} {ds : List (Fin 4)} {m t : ℕ}
variable {V W : Label}
open LatticeGap.Smooth
variable {Φ : Smooth} {x y : R4} {c : Fin 3}
variable {w v : R4 → Fin 3 → ℂ}
variable {s u : ℝ} {ρ σ : Fin 4}

/-! Elementary polynomial changes of coordinates fixing the origin. -/

def axis (i : Fin 4) : R4 →L[ℝ] ℝ := ContinuousLinearMap.proj i

def disp (i : Fin 4) (s u : ℝ) (x : R4) : ℝ :=
  s * axis i x + (u/2) * (axis i x * axis i x)

def shear (i j : Fin 4) (s u : ℝ) (x : R4) : R4 :=
  x + disp i s u x • direction j

def rate (i : Fin 4) (s u : ℝ) (x : R4) : ℝ := s + u * axis i x

def slope (i : Fin 4) (s u : ℝ) (x : R4) : ℂ := rate i s u x

theorem axis_dir (i k : Fin 4) : axis i (direction k) = if k = i then 1 else 0 := by
  change (Pi.single k (1:ℝ) : R4) i = _
  by_cases e : i = k <;> simp [Pi.single_apply,e,Ne.symm]

theorem disp_smooth (i : Fin 4) (s u : ℝ) : ContDiff ℝ ∞ (disp i s u) := by
  exact (contDiff_const.mul (axis i).contDiff).add
    (contDiff_const.mul ((axis i).contDiff.mul (axis i).contDiff))

theorem rate_smooth (i : Fin 4) (s u : ℝ) : ContDiff ℝ ∞ (rate i s u) := by
  exact contDiff_const.add (contDiff_const.mul (axis i).contDiff)

theorem slope_smooth (i : Fin 4) (s u : ℝ) : ContDiff ℝ ∞ (slope i s u) :=
  Complex.ofRealCLM.contDiff.comp (rate_smooth i s u)

theorem shear_smooth (i j : Fin 4) (s u : ℝ) : ContDiff ℝ ∞ (shear i j s u) :=
  contDiff_id.add ((disp_smooth i s u).smul contDiff_const)

theorem shear_origin (i j : Fin 4) (s u : ℝ) : shear i j s u 0 = 0 := by
  simp [shear,disp]

theorem slope_origin (i : Fin 4) (s u : ℝ) : slope i s u 0 = s := by
  simp [slope,rate]

theorem disp_deriv (i k : Fin 4) (s u : ℝ) (x : R4) :
    fderiv ℝ (disp i s u) x (direction k) =
      if k = i then rate i s u x else 0 := by
  have h := (axis i).differentiableAt (x := x)
  unfold disp rate
  rw [fderiv_add (h.const_mul s) ((h.mul h).const_mul (u/2)),
    fderiv_const_mul h, fderiv_const_mul (h.mul h), fderiv_mul h h,
    (axis i).fderiv]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    smul_eq_mul,axis_dir]
  split <;> ring

theorem shear_deriv (i j k : Fin 4) (s u : ℝ) (x : R4) :
    fderiv ℝ (shear i j s u) x (direction k) =
      direction k + (if k = i then rate i s u x else 0) • direction j := by
  have h := (disp_smooth i s u).differentiable (by simp) x
  have g : DifferentiableAt ℝ (fun _ : R4 => direction j) x := differentiableAt_const _
  change fderiv ℝ (fun y => id y + disp i s u y • direction j) x _ = _
  rw [fderiv_add (differentiableAt_id) (h.smul g),fderiv_id,fderiv_smul h g]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.smulRight_apply,fderiv_const,
    Pi.zero_apply,ContinuousLinearMap.zero_apply,smul_zero,zero_add,disp_deriv,add_zero]

theorem slope_deriv (i k : Fin 4) (s u : ℝ) (x : R4) :
    fderiv ℝ (slope i s u) x (direction k) = delta i k * (u:ℂ) := by
  have g := (rate_smooth i s u).differentiable (by simp) x
  have h := (axis i).differentiableAt (x := x)
  change fderiv ℝ (Complex.ofRealCLM ∘ rate i s u) x _ = _
  rw [fderiv_comp x Complex.ofRealCLM.differentiableAt g,Complex.ofRealCLM.fderiv]
  unfold rate
  rw [fderiv_add (differentiableAt_const _) (h.const_mul u),fderiv_const_mul h,
    (axis i).fderiv,fderiv_const,Pi.zero_apply,zero_add]
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,
    smul_eq_mul,axis_dir,Complex.ofRealCLM_apply,delta]
  split <;> simp

/-! Directional chain and product rules for the shear. -/

def componentRate (i k : Fin 4) (s u : ℝ) (x : R4) : ℂ :=
  delta i k * slope i s u x

theorem rate_component_smooth (i k : Fin 4) (s u : ℝ) :
    ContDiff ℝ ∞ (componentRate i k s u) :=
  contDiff_const.mul (slope_smooth i s u)

theorem rate_component_deriv (i ρ σ : Fin 4) (s u : ℝ) (x : R4) :
    fderiv ℝ (componentRate i σ s u) x (direction ρ) =
      delta i σ * (delta i ρ * (u:ℂ)) := by
  have h := (slope_smooth i s u).differentiable (by simp) x
  unfold componentRate
  rw [fderiv_const_mul h,ContinuousLinearMap.smul_apply,slope_deriv,smul_eq_mul]

theorem composed_partial (i j k : Fin 4) (s u : ℝ) (x : R4)
    (h : ContDiff ℝ ∞ w) :
    partialD k (w ∘ shear i j s u) x =
      partialD k w (shear i j s u x) +
        componentRate i k s u x • partialD j w (shear i j s u x) := by
  change fderiv ℝ (w ∘ shear i j s u) x (direction k) = _
  rw [fderiv_comp x (h.differentiable (by simp) _)
    ((shear_smooth i j s u).differentiable (by simp) _),
    ContinuousLinearMap.comp_apply,shear_deriv,map_add,map_smul]
  unfold componentRate delta slope
  split
  · rw [one_mul,Complex.coe_smul]
    rfl
  simp [partialD]
  rfl

theorem smul_partial (f : R4 → ℂ) (hf : ContDiff ℝ ∞ f) (h : ContDiff ℝ ∞ w)
    (k : Fin 4) (x : R4) :
    partialD k (fun y => f y • w y) x =
      f x • partialD k w x + fderiv ℝ f x (direction k) • w x := by
  change fderiv ℝ (fun y => f y • w y) x (direction k) = _
  rw [fderiv_smul (hf.differentiable (by simp) x) (h.differentiable (by simp) x),
    ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply]
  rfl

theorem scaled_smooth {f : R4 → ℂ} (hf : ContDiff ℝ ∞ f) (h : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ (fun x => f x • w x) :=
  contDiff_pi.mpr fun c => hf.mul (contDiff_pi.mp h c)

theorem split_partial (hw : ContDiff ℝ ∞ w) (hv : ContDiff ℝ ∞ v) (k : Fin 4) (x : R4) :
    partialD k (fun y => w y + v y) x = partialD k w x + partialD k v x := by
  unfold partialD
  rw [fderiv_add (hw.differentiable (by simp) _) (hv.differentiable (by simp) _),
    ContinuousLinearMap.add_apply]

theorem cross_first (x y z : Fin 3 → ℂ) :
    cross (x+y) z = cross x z + cross y z := by
  ext c
  fin_cases c <;> simp [cross] <;> ring

theorem cross_last (x y z : Fin 3 → ℂ) :
    cross x (y+z) = cross x y + cross x z := (crossL x).map_add _ _

theorem cross_repeat (x : Fin 3 → ℂ) : cross x x = 0 := by
  ext c
  fin_cases c <;> simp [cross] <;> ring

/-! Pullback of a real connection and Grassmann coefficients. -/

def pull (Φ : Smooth) (i j : Fin 4) (s u : ℝ) : Smooth where
  A k x := Φ.A k (shear i j s u x) +
    (if k = i then rate i s u x else 0) • Φ.A j (shear i j s u x)
  A_smooth k := by
    have h := shear_smooth i j s u
    apply ((Φ.A_smooth k).comp h).add
    apply ContDiff.smul _ ((Φ.A_smooth j).comp h)
    by_cases e : k = i
    · simpa only [if_pos e] using rate_smooth i s u
    simp only [if_neg e]
    exact contDiff_const
  size := Φ.size
  ψ k α := Φ.ψ k α ∘ shear i j s u
  ψ_smooth k α := (Φ.ψ_smooth k α).comp (shear_smooth i j s u)

theorem pull_pot (Φ : Smooth) (i j k : Fin 4) (s u : ℝ) :
    (pull Φ i j s u).pot k =
      fun x => (Φ.pot k ∘ shear i j s u) x +
        componentRate i k s u x • (Φ.pot j ∘ shear i j s u) x := by
  funext x c
  simp only [pull,pot,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    Function.comp_apply,componentRate,delta,slope]
  split <;> simp

theorem pull_pot_deriv (Φ : Smooth) (i j ρ σ : Fin 4) (s u : ℝ) (x : R4) :
    partialD ρ ((pull Φ i j s u).pot σ) x =
      (partialD ρ (Φ.pot σ) (shear i j s u x) +
        componentRate i ρ s u x • partialD j (Φ.pot σ) (shear i j s u x)) +
      (componentRate i σ s u x • (partialD ρ (Φ.pot j) (shear i j s u x) +
        componentRate i ρ s u x • partialD j (Φ.pot j) (shear i j s u x)) +
        (delta i σ * (delta i ρ * (u:ℂ))) • Φ.pot j (shear i j s u x)) := by
  have d := shear_smooth i j s u
  have e := (pot_smooth Φ j).comp d
  have g := rate_component_smooth i σ s u
  rw [pull_pot,split_partial ((pot_smooth Φ σ).comp d) (scaled_smooth g e),
    smul_partial _ g e,composed_partial i j ρ s u x (pot_smooth Φ σ),
    composed_partial i j ρ s u x (pot_smooth Φ j),rate_component_deriv]
  rfl

theorem pull_cov (Φ : Smooth) (i j k : Fin 4) (s u : ℝ) (h : ContDiff ℝ ∞ w) :
    (pull Φ i j s u).cov k (w ∘ shear i j s u) =
      fun x => Φ.cov k w (shear i j s u x) +
        componentRate i k s u x • Φ.cov j w (shear i j s u x) := by
  funext x
  unfold cov
  rw [pull_pot,composed_partial _ _ _ _ _ _ h,cross_first,cross_smul_left]
  simp only [Function.comp_apply,smul_add]
  abel

theorem pull_curv (Φ : Smooth) (i j ρ σ : Fin 4) (s u : ℝ) :
    (pull Φ i j s u).curvature ρ σ =
      fun x => Φ.curvature ρ σ (shear i j s u x) +
        (componentRate i ρ s u x • Φ.curvature j σ (shear i j s u x) +
        componentRate i σ s u x • Φ.curvature ρ j (shear i j s u x)) := by
  funext x
  unfold curvature
  rw [pull_pot_deriv,pull_pot_deriv,pull_pot,pull_pot]
  simp only [Function.comp_apply,cross_first,cross_last,cross_smul_left,cross_smul_right,
    cross_repeat,smul_zero]
  module

#print axioms TensorJets.axis
#print axioms TensorJets.disp
#print axioms TensorJets.shear
#print axioms TensorJets.rate
#print axioms TensorJets.slope
#print axioms TensorJets.axis_dir
#print axioms TensorJets.disp_smooth
#print axioms TensorJets.rate_smooth
#print axioms TensorJets.slope_smooth
#print axioms TensorJets.shear_smooth
#print axioms TensorJets.shear_origin
#print axioms TensorJets.slope_origin
#print axioms TensorJets.disp_deriv
#print axioms TensorJets.shear_deriv
#print axioms TensorJets.slope_deriv
#print axioms TensorJets.componentRate
#print axioms TensorJets.rate_component_smooth
#print axioms TensorJets.rate_component_deriv
#print axioms TensorJets.composed_partial
#print axioms TensorJets.smul_partial
#print axioms TensorJets.scaled_smooth
#print axioms TensorJets.split_partial
#print axioms TensorJets.cross_first
#print axioms TensorJets.cross_last
#print axioms TensorJets.cross_repeat
#print axioms TensorJets.pull
#print axioms TensorJets.pull_pot
#print axioms TensorJets.pull_pot_deriv
#print axioms TensorJets.pull_cov
#print axioms TensorJets.pull_curv

end TensorJets
end
