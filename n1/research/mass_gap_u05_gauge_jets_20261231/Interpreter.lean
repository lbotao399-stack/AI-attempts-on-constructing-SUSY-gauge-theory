import TensorJets.Pullback

/-! # All derivative orders and exact classical readings -/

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
open JetExpr
variable {e : JetExpr}

/-! Separate scalar and Grassmann coordinates of a pulled-back generator. -/

theorem cov_nil (Φ : Smooth) (k : Fin 4) :
    Φ.cov k (fun _ => 0) = fun _ => 0 := by
  funext x
  change partialD k (fun _ => (0:Fin 3 → ℂ)) x + crossL (Φ.pot k x) 0 = 0
  simp [partialD]

def view (Φ : Smooth) : Option (Fin Φ.size) → Letter → R4 → Fin 3 → ℂ
  | none, .curv ds ρ σ => Φ.covs ds (Φ.curvature ρ σ)
  | some a, .gluino ds α => Φ.covs ds (Φ.ψ a α)
  | _, _ => fun _ => 0

theorem view_smooth (Φ : Smooth) (q : Option (Fin Φ.size)) (z : Letter) :
    ContDiff ℝ ∞ (view Φ q z) := by
  cases q <;> cases z
  · exact covs_smooth _ _ (curvature_smooth _ _ _)
  · exact contDiff_const
  · exact contDiff_const
  exact covs_smooth _ _ (Φ.ψ_smooth _ _)

theorem view_der (Φ : Smooth) (q : Option (Fin Φ.size)) (z : Letter) (k : Fin 4) :
    view Φ q (z.der k) = Φ.cov k (view Φ q z) := by
  cases q <;> cases z <;> first | rfl | exact (cov_nil _ _).symm

/-- Recombine all scalar observations of a single generator. -/
def pack (m : ℕ) : (Option (Fin m) → ℂ) →ₗ[ℂ] Grassmann m where
  toFun f := algebraMap ℂ _ (f none) + ExteriorAlgebra.ι ℂ (fun k => f (some k))
  map_add' f g := by
    have e : (fun k => (f+g) (some k)) =
        (fun k => f (some k)) + (fun k => g (some k)) := rfl
    rw [e,Pi.add_apply,map_add,map_add]
    abel
  map_smul' r f := by
    change algebraMap ℂ _ (r * f none) + ExteriorAlgebra.ι ℂ (r • (fun k => f (some k))) =
      r • (algebraMap ℂ _ (f none) + ExteriorAlgebra.ι ℂ (fun k => f (some k)))
    rw [map_mul,map_smul,smul_add,Algebra.smul_def r (algebraMap ℂ _ (f none))]

theorem pack_view (Φ : Smooth) (z : Letter) (c : Fin 3) :
    pack Φ.size (fun q => view Φ q z 0 c) = Φ.value (FreeAlgebra.ι ℂ (z,c)) := by
  cases z <;> simp [pack,view,value,Smooth.factor,show (fun _ : Fin Φ.size => (0:ℂ)) = 0 from rfl]

def probe (Φ : Smooth) (q : Option (Fin Φ.size)) (i j : Fin 4) (s u : ℝ) :
    JetExpr → R4 → Fin 3 → ℂ
  | leaf z => view Φ q z ∘ shear i j s u
  | zero => fun _ => 0
  | plus e f => fun x => probe Φ q i j s u e x + probe Φ q i j s u f x
  | lin e => fun x => slope i s u x • probe Φ q i j s u e x
  | quad e => fun x => (u:ℂ) • probe Φ q i j s u e x

theorem probe_smooth (Φ : Smooth) (q : Option (Fin Φ.size)) (i j : Fin 4) (s u : ℝ)
    (e : JetExpr) : ContDiff ℝ ∞ (probe Φ q i j s u e) := by
  induction e with
  | leaf z => exact (view_smooth Φ q z).comp (shear_smooth i j s u)
  | zero => exact contDiff_const
  | plus e f a b => exact a.add b
  | lin e h => exact scaled_smooth (slope_smooth i s u) h
  | quad e h => exact h.const_smul _

theorem probe_tick (Φ : Smooth) (q : Option (Fin Φ.size)) (i j k : Fin 4) (s u : ℝ)
    (e : JetExpr) (x : R4) :
    probe Φ q i j s u (tick i k e) x = delta i k • probe Φ q i j s u e x := by
  unfold tick delta
  split
  · rw [one_smul]
  rw [zero_smul]; rfl

/-! Iterated covariant derivatives commute with the expression interpreter. -/

theorem cov_slope (Φ : Smooth) (i k : Fin 4) (s u : ℝ) (h : ContDiff ℝ ∞ w) :
    Φ.cov k (fun y => slope i s u y • w y) =
      fun y => slope i s u y • Φ.cov k w y + delta i k • (u:ℂ) • w y := by
  funext y
  unfold cov
  rw [smul_partial _ (slope_smooth i s u) h,slope_deriv,cross_smul_right,mul_smul,smul_add]
  abel

theorem probe_step (Φ : Smooth) (q : Option (Fin Φ.size)) (i j k : Fin 4) (s u : ℝ)
    (e : JetExpr) : probe Φ q i j s u (step i j k e) =
      (pull Φ i j s u).cov k (probe Φ q i j s u e) := by
  induction e with
  | leaf z =>
    rw [step,probe,probe,probe,pull_cov _ _ _ _ _ _ (view_smooth _ _ _)]
    funext x
    simp only [probe_tick,probe,view_der,Function.comp_apply,componentRate,mul_smul]
  | zero => exact (cov_nil _ _).symm
  | plus e f a b =>
    rw [step,probe,probe,a,b,
      cov_add _ _ (probe_smooth _ _ _ _ _ _ _) (probe_smooth _ _ _ _ _ _ _)]
  | lin e h =>
    rw [step,probe,probe,probe,h,
      cov_slope _ _ _ _ _ (probe_smooth _ _ _ _ _ _ _)]
    funext x
    rw [probe_tick,probe]
  | quad e h =>
    rw [step,probe,probe,h]
    exact (covs_smul _ _ (probe_smooth _ _ _ _ _ _ _) [k]).symm

theorem probe_tensor (Φ : Smooth) (q : Option (Fin Φ.size))
    (i j ρ σ : Fin 4) (s u : ℝ) :
    probe Φ q i j s u (tensor i j ρ σ) =
      view (pull Φ i j s u) q (.curv [] ρ σ) := by
  funext x
  cases q with
  | none =>
    change _ = (pull Φ i j s u).curvature ρ σ x
    rw [pull_curv]
    simp only [tensor,probe,probe_tick,Function.comp_apply,componentRate,mul_smul]
    rfl
  | some a =>
    simp only [tensor,probe,probe_tick,Function.comp_apply,view,smul_zero,add_zero]

theorem probe_drag (Φ : Smooth) (q : Option (Fin Φ.size)) (i j : Fin 4)
    (s u : ℝ) (z : Letter) :
    probe Φ q i j s u (drag i j z) = view (pull Φ i j s u) q z := by
  cases z with
  | curv ds ρ σ =>
    induction ds with
    | nil => exact probe_tensor Φ q i j ρ σ s u
    | cons k ds ih =>
      change probe Φ q i j s u (drag i j ((Letter.curv ds ρ σ).der k)) = view (pull Φ i j s u) q ((Letter.curv ds ρ σ).der k)
      rw [drag_der,probe_step,ih,view_der]
  | gluino ds α =>
    induction ds with
    | nil => cases q <;> rfl
    | cons k ds ih =>
      change probe Φ q i j s u (drag i j ((Letter.gluino ds α).der k)) = view (pull Φ i j s u) q ((Letter.gluino ds α).der k)
      rw [drag_der,probe_step,ih,view_der]

/-! The exact all-orders transformation at the origin. -/

theorem probe_pack (Φ : Smooth) (i j : Fin 4) (s u : ℝ) (c : Fin 3) (e : JetExpr) :
    pack Φ.size (fun q => probe Φ q i j s u e 0 c) = Φ.value (emit s u c e) := by
  induction e with
  | leaf z =>
    simp only [probe,Function.comp_apply,shear_origin,pack_view,emit]
  | zero =>
    change pack Φ.size 0 = Φ.value 0
    rw [map_zero,map_zero]
  | plus e f a b =>
    change pack Φ.size ((fun q => probe Φ q i j s u e 0 c) +
      (fun q => probe Φ q i j s u f 0 c)) = _
    rw [map_add,a,b,emit,map_add]
  | lin e h =>
    change pack Φ.size (slope i s u 0 • (fun q => probe Φ q i j s u e 0 c)) = _
    rw [slope_origin,map_smul,h,emit,map_smul]
  | quad e h =>
    change pack Φ.size ((u:ℂ) • (fun q => probe Φ q i j s u e 0 c)) = _
    rw [map_smul,h,emit,map_smul]

def readPull (Φ : Smooth) (i j : Fin 4) (s u : ℝ) : Raw →ₐ[ℂ] Grassmann Φ.size :=
  (pull Φ i j s u).value

theorem pull_generator (Φ : Smooth) (i j : Fin 4) (s u : ℝ) (p : Factor) :
    readPull Φ i j s u (FreeAlgebra.ι ℂ p) = Φ.value (emit s u p.2 (drag i j p.1)) := by
  rw [← probe_pack Φ i j]
  have h := pack_view (pull Φ i j s u) p.1 p.2
  simp only [probe_drag]
  exact h.symm

theorem pull_identity (Φ : Smooth) (i j : Fin 4) :
    readPull Φ i j 0 0 = Φ.value := by
  apply FreeAlgebra.hom_ext
  funext p
  change readPull Φ i j 0 0 (FreeAlgebra.ι ℂ p) = Φ.value (FreeAlgebra.ι ℂ p)
  rw [pull_generator,Complex.ofReal_zero,emit_drag]

#print axioms TensorJets.cov_nil
#print axioms TensorJets.view
#print axioms TensorJets.view_smooth
#print axioms TensorJets.view_der
#print axioms TensorJets.pack
#print axioms TensorJets.pack_view
#print axioms TensorJets.probe
#print axioms TensorJets.probe_smooth
#print axioms TensorJets.probe_tick
#print axioms TensorJets.cov_slope
#print axioms TensorJets.probe_step
#print axioms TensorJets.probe_tensor
#print axioms TensorJets.probe_drag
#print axioms TensorJets.probe_pack
#print axioms TensorJets.readPull
#print axioms TensorJets.pull_generator
#print axioms TensorJets.pull_identity

end TensorJets
end
