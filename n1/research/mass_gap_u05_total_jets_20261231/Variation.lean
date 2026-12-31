import TotalJets.Lowering
import TotalJets.Translation
import TotalJets.Directional

/-! # Variations of all gluinos in a fixed smooth gauge field -/

noncomputable section
namespace TotalJets
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000

open Filter Topology Function LatticeGap
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.Symmetry
open scoped ContDiff
variable {n : ℕ} {P Q : Raw} {μ ν : Fin 4}
open LatticeDag
open LatticeGap.Smooth
variable {ds : List (Fin 4)} {a : Fin 3} {α : Fin 4} {m k : ℕ}
variable {Φ : Smooth} {x y : R4} {w v : R4 → Fin 3 → ℂ}

/-! Multiplication by a coordinate and the full connection, evaluated away from the origin. -/

def coord (μ : Fin 4) : R4 →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (ContinuousLinearMap.proj μ)

theorem coord_axis (μ ν : Fin 4) : coord μ (direction ν) = if ν = μ then 1 else 0 := by
  change (↑((Pi.single ν (1:ℝ) : R4) μ) : ℂ) = _
  by_cases e : μ = ν <;> simp [Pi.single_apply,e,Ne.symm]

theorem cov_add (Φ : Smooth) (ν : Fin 4)
    (h : ContDiff ℝ ∞ w) (g : ContDiff ℝ ∞ v) :
    Φ.cov ν (fun x => w x + v x) = fun x => Φ.cov ν w x + Φ.cov ν v x := by
  funext x
  change partialD ν (fun y => w y + v y) x + crossL (Φ.pot ν x) (w x + v x) =
    partialD ν w x + crossL (Φ.pot ν x) (w x) + (partialD ν v x + crossL (Φ.pot ν x) (v x))
  unfold partialD
  rw [fderiv_add (h.differentiable (by simp) x) (g.differentiable (by simp) x),
    ContinuousLinearMap.add_apply, map_add]
  abel

theorem cov_coord (Φ : Smooth) (μ ν : Fin 4) (h : ContDiff ℝ ∞ w) :
    Φ.cov ν (fun x => coord μ x • w x) =
      fun x => coord μ x • Φ.cov ν w x + if ν = μ then w x else 0 := by
  funext x
  change fderiv ℝ (fun y => coord μ y • w y) x (direction ν) +
    cross (Φ.pot ν x) (coord μ x • w x) =
    coord μ x • (fderiv ℝ w x (direction ν) + cross (Φ.pot ν x) (w x)) +
      if ν = μ then w x else 0
  rw [fderiv_smul ((coord μ).differentiableAt) (h.differentiable (by simp) x),
    (coord μ).fderiv, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, coord_axis, cross_smul_right,smul_add]
  split <;> simp only [one_smul,zero_smul] <;> abel

/-! Transport of a linear gluino variation through every iterated covariant derivative. -/

def deleted (Φ : Smooth) (μ : Fin 4) (ds : List (Fin 4)) (w : R4 → Fin 3 → ℂ) :
    R4 → Fin 3 → ℂ :=
  fun x => omitOne μ ds (fun l => Φ.covs l w x)

theorem deleted_smooth (Φ : Smooth) (μ : Fin 4) (ds : List (Fin 4))
    (h : ContDiff ℝ ∞ w) : ContDiff ℝ ∞ (deleted Φ μ ds w) := by
  unfold deleted omitOne
  exact ContDiff.sum fun i _ => covs_smooth Φ (ds.eraseIdx i) h

theorem cov_deleted (Φ : Smooth) (μ ν : Fin 4) (ds : List (Fin 4))
    (h : ContDiff ℝ ∞ w) :
    Φ.cov ν (deleted Φ μ ds w) =
      fun x => omitOne μ ds (fun l => Φ.covs (ν::l) w x) := by
  have key := covs_comb Φ (spots μ ds) (fun _ => 1)
    (v := fun i => Φ.covs (ds.eraseIdx i) w) (fun i => covs_smooth Φ _ h) [ν]
  simp only [one_smul] at key
  exact key

theorem coord_smooth (μ : Fin 4) (h : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ (fun x => coord μ x • w x) :=
  contDiff_pi.mpr fun a => (coord μ).contDiff.mul (contDiff_pi.mp h a)

theorem covs_coord (Φ : Smooth) (μ : Fin 4) (ds : List (Fin 4))
    (h : ContDiff ℝ ∞ w) :
    Φ.covs ds (fun x => coord μ x • w x) =
      fun x => coord μ x • Φ.covs ds w x + deleted Φ μ ds w x := by
  induction ds with
  | nil =>
    funext x
    rw [deleted,omit_nil,add_zero]
    rfl
  | cons ν ds ih =>
    change Φ.cov ν (Φ.covs ds _) = _
    rw [ih,cov_add Φ ν (coord_smooth μ (covs_smooth Φ ds h))
      (deleted_smooth Φ μ ds h), cov_coord Φ μ ν (covs_smooth Φ ds h),cov_deleted Φ μ ν ds h]
    funext x
    rw [deleted,omit_cons,add_assoc]
    congr 1
    exact add_comm _ _

theorem covs_add (Φ : Smooth) (ds : List (Fin 4)) (h : ContDiff ℝ ∞ w)
    (g : ContDiff ℝ ∞ v) :
    Φ.covs ds (fun x => w x + v x) = fun x => Φ.covs ds w x + Φ.covs ds v x := by
  induction ds with
  | nil => rfl
  | cons ν ds ih =>
    change Φ.cov ν (Φ.covs ds _) = _
    rw [ih]
    exact cov_add Φ ν (covs_smooth Φ ds h) (covs_smooth Φ ds g)

/-! Test the label quotient on the original smooth background with gluinos multiplied by 1 + t x. -/

def vary (Φ : Smooth) (μ : Fin 4) (t : ℝ) : Smooth where
  A := Φ.A
  A_smooth := Φ.A_smooth
  size := Φ.size
  ψ k α x := Φ.ψ k α x + (t:ℂ) • coord μ x • Φ.ψ k α x
  ψ_smooth k α := (Φ.ψ_smooth k α).add ((coord_smooth μ (Φ.ψ_smooth k α)).const_smul _)

theorem vary_zero (Φ : Smooth) (μ : Fin 4) : vary Φ μ 0 = Φ := by
  simp [vary]

theorem vary_apply (Φ : Smooth) (μ : Fin 4) (t : ℝ) (k : Fin Φ.size)
    (α : Fin 4) (ds : List (Fin 4)) :
    (vary Φ μ t).covs ds ((vary Φ μ t).ψ k α) 0 =
      Φ.covs ds (Φ.ψ k α) 0 + (t:ℂ) • deleted Φ μ ds (Φ.ψ k α) 0 := by
  change Φ.covs ds (fun x => Φ.ψ k α x + (t:ℂ) • coord μ x • Φ.ψ k α x) 0 = _
  have s := Φ.ψ_smooth k α
  rw [covs_add Φ ds s ((coord_smooth μ s).const_smul (t:ℂ)),
    covs_smul Φ (t:ℂ) (coord_smooth μ s), covs_coord Φ μ ds s]
  simp only [map_zero,zero_smul,zero_add]

theorem value_peel (Φ : Smooth) (μ : Fin 4) (ds : List (Fin 4)) (α : Fin 4) (a : Fin 3) :
    Φ.value (peel μ (.gluino ds α,a)) =
      ExteriorAlgebra.ι ℂ (fun k => deleted Φ μ ds (Φ.ψ k α) 0 a) := by
  rw [peel,omitOne,map_sum]
  simp only [value,FreeAlgebra.lift_ι_apply,Smooth.factor,← map_sum]
  congr 1
  funext k
  simp only [deleted,omitOne,Finset.sum_apply]

theorem vary_factor (Φ : Smooth) (μ : Fin 4) (t : ℝ) (p : Factor) :
    (vary Φ μ t).value (FreeAlgebra.ι ℂ p) =
      Φ.value (FreeAlgebra.ι ℂ p) + (t:ℂ) • Φ.value (peel μ p) := by
  obtain ⟨_ | _, a⟩ := p
  · rw [peel,map_zero,smul_zero,add_zero]
    simp only [value,FreeAlgebra.lift_ι_apply,Smooth.factor]
    rfl
  rw [value_peel]
  simp only [value,FreeAlgebra.lift_ι_apply,Smooth.factor,vary_apply,← map_smul,← map_add]
  rfl

/-! Descend through all smooth-configuration identities, including nonlinear ones. -/

def varied (Φ : Smooth) (μ : Fin 4) (t : ℝ) : Raw →ₐ[ℂ] Grassmann Φ.size :=
  (vary Φ μ t).value

theorem varied_zero (Φ : Smooth) (μ : Fin 4) : varied Φ μ 0 = Φ.value := by
  apply FreeAlgebra.hom_ext
  funext p
  change (vary Φ μ 0).value (FreeAlgebra.ι ℂ p) = Φ.value (FreeAlgebra.ι ℂ p)
  rw [vary_factor,Complex.ofReal_zero,zero_smul,add_zero]

theorem affine_flow {A : Type} [AddCommGroup A] [Module ℂ A] (a b : A) :
    Flow (0:ℝ) 1 (fun t => a + (t:ℂ) • b) b := by
  have h := (Flow.const (0:ℝ) 1 a).add
    (Flow.atom (fun t : ℝ => (t:ℂ)) b Complex.ofRealCLM.contDiff)
  have e : fderiv ℝ (fun t : ℝ => (t:ℂ)) 0 1 = 1 := by
    change fderiv ℝ Complex.ofRealCLM 0 1 = 1
    rw [Complex.ofRealCLM.fderiv]
    exact Complex.ofReal_one
  rwa [e,one_smul,zero_add] at h

theorem varied_flow (Φ : Smooth) (μ : Fin 4) (P : Raw) :
    Flow (0:ℝ) 1 (fun t => varied Φ μ t P) (Φ.value (lower μ P)) := by
  have h := lift_flow (x := (0:ℝ)) (v := 1) (varied Φ μ) (peel μ) (by
    intro p
    rw [varied_zero]
    have e : (fun t => varied Φ μ t (FreeAlgebra.ι ℂ p)) =
        fun t : ℝ => Φ.value (FreeAlgebra.ι ℂ p) + (t:ℂ) • Φ.value (peel μ p) :=
      funext fun t => vary_factor Φ μ t p
    rw [e]
    exact affine_flow _ _) P
  rw [varied_zero] at h
  exact h

theorem lower_zero (μ : Fin 4) (h : P ∈ classicalZero) : lower μ P ∈ classicalZero := by
  apply mem_zero.mpr
  intro Φ
  have z : (fun t => varied Φ μ t P) = (fun _ => 0) :=
    funext fun t => mem_zero.mp h (vary Φ μ t)
  have d := varied_flow Φ μ P
  rw [z] at d
  exact d.unique (Flow.const _ _ _)

#print axioms TotalJets.coord
#print axioms TotalJets.coord_axis
#print axioms TotalJets.cov_add
#print axioms TotalJets.cov_coord
#print axioms TotalJets.deleted
#print axioms TotalJets.deleted_smooth
#print axioms TotalJets.cov_deleted
#print axioms TotalJets.coord_smooth
#print axioms TotalJets.covs_coord
#print axioms TotalJets.covs_add
#print axioms TotalJets.vary
#print axioms TotalJets.vary_zero
#print axioms TotalJets.vary_apply
#print axioms TotalJets.value_peel
#print axioms TotalJets.vary_factor
#print axioms TotalJets.varied
#print axioms TotalJets.varied_zero
#print axioms TotalJets.affine_flow
#print axioms TotalJets.varied_flow
#print axioms TotalJets.lower_zero

end TotalJets
end
