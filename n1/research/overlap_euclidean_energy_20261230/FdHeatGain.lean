import FdHeatDeriv
import GoT.Lib.Move

/-!
# One energy derivative leaves a positive heat factor
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue ChiralValues
namespace FieldReconstruction
variable {T : Theory}

def heatStep (B : T.U.BorelCalculus) (s : ℝ) : T.H →L[ℂ] T.H :=
  B.read (heat s) + (-Complex.I) • B.read (slope s (EuclideanSpace.single 0 1))

theorem heat_step (B : T.U.BorelCalculus) {t : ℝ} (h : 0 < t) (v : T.H) :
    T.U.energy 1 (warm B h v) = warm B (half_pos h) (heatStep B (t/2) v) := by
  have f : B.read (heat t) v = B.read (heat (t/2)) (B.read (heat (t/2)) v) := by
    have a := (heat_semigroup B).2.2 (t/2) (t/2) (half_pos h).le (half_pos h).le
    rw [add_halves] at a
    rw [a,ContinuousLinearMap.mul_apply]
  have g (e : E4) : (T.U.gen e (warm B h v) : T.H) =
      B.read (heat (t/2)) (B.read (slope (t/2) e) v) := by
    change fderiv ℝ (fun x => T.U.trans x (B.read (heat t) v)) 0 e = _
    rw [(orbit_deriv B h v 0).fderiv]
    change T.U.trans 0 (B.read (slope t e) v) = _
    rw [Move.trans_zero,split_slope B h]
  refine Subtype.ext ?_
  simp only [PoincareRep.energy,pow_one,LinearMap.add_apply,Module.End.one_apply,
    PoincareRep.P,if_true,LinearMap.smul_apply,Submodule.coe_add,Submodule.coe_smul_of_tower]
  rw [g]
  change B.read (heat t) v + _ = B.read (heat (t/2)) (heatStep B (t/2) v)
  rw [f,heatStep,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,map_add,map_smul]

theorem heat_continuous (B : T.U.BorelCalculus) (k : ℕ) {t : ℝ} (h : 0 < t) :
    Continuous (fun v : T.H => (T.U.energy k (warm B h v) : T.H)) := by
  induction k generalizing t with
  | zero =>
    simp only [PoincareRep.energy,pow_zero,Module.End.one_apply]
    exact (B.read (heat t)).continuous
  | succ k ih =>
    have i (w : T.U.smooth) :
        T.U.energy (k+1) w = T.U.energy k (T.U.energy 1 w) := by
      simp only [PoincareRep.energy,pow_succ,pow_zero,Module.End.mul_apply,Module.End.one_apply]
    simp only [i,heat_step]
    exact (ih (half_pos h)).comp (heatStep B (t/2)).continuous

theorem smoothing : SmoothingClaim := by
  intro T B t h
  refine ⟨heat_smooth B h,fun k => ?_⟩
  let L : T.H →L[ℂ] T.H :=
    { toLinearMap := T.U.smooth.subtype ∘ₗ T.U.energy k ∘ₗ warm B h
      cont := heat_continuous B k h }
  refine ⟨‖L‖,norm_nonneg _,fun v w hw => ?_⟩
  have e : w = warm B h v := Subtype.ext hw
  rw [e]
  exact L.le_opNorm v

#print axioms FieldReconstruction.heatStep
#print axioms FieldReconstruction.heat_step
#print axioms FieldReconstruction.heat_continuous
#print axioms FieldReconstruction.smoothing
end FieldReconstruction
