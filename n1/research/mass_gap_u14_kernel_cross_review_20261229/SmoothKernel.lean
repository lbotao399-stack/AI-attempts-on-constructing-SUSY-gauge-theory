import KernelRegularity
import SampledWord

/-! # The space of smooth twisted zero modes -/
noncomputable section
namespace XuGap.MagneticKernel
open XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators ContDiff Topology
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

open Set MeasureTheory Filter
open XuGap.NativePTransitions947
open XuGap.MagneticMixedDerivatives947 (e)

theorem slash_harmonic (ε : ℝ) (f : Vec → Fiber) : harmonic ε f ↔ ∀ x, slashRead ε f x = 0 := by
  refine forall_congr' fun x => ?_
  rw [slash_physical]
  constructor
  · intro h
    exact PiLp.ext h
  · intro h j
    exact congrFun h j

def fiberScale (c : ℂ) : Fiber →L[ℝ] Fiber := (c • ContinuousLinearMap.id ℂ Fiber).restrictScalars ℝ

/-- Smooth twisted fields with vanishing covariant Dirac operator. -/
def smoothKernel (ε : ℝ) : Submodule ℂ (Vec → Fiber) where
  carrier := {f | ContDiff ℝ ∞ f ∧ periodicColor f ∧ harmonic ε f}
  zero_mem' := by
    refine ⟨contDiff_const,fun x i => (map_zero (fiberAct _)).symm,(slash_harmonic ε _).mpr fun x => ?_⟩
    have a : ContDiff ℝ 2 (0 : Vec → Fiber) := contDiff_const
    rw [slash_symbol ε a]
    have d : fderiv ℝ (0 : Vec → Fiber) x = 0 := (hasFDerivAt_const (0:Fiber) x).fderiv
    rw [d,Pi.zero_apply,map_zero,add_zero]
    exact Finset.sum_eq_zero fun i _ => map_zero (gammaFiber i)
  add_mem' := by
    rintro f g ⟨a,b,c⟩ ⟨a',b',c'⟩
    have k : ContDiff ℝ ∞ (f+g) := a.add a'
    refine ⟨k,fun x i => ?_,(slash_harmonic ε _).mpr fun x => ?_⟩
    · rw [Pi.add_apply,Pi.add_apply,b,b',map_add]
    have h := (slash_harmonic ε f).mp c x
    have h' := (slash_harmonic ε g).mp c' x
    rw [slash_symbol ε (a.of_le two_le)] at h
    rw [slash_symbol ε (a'.of_le two_le)] at h'
    rw [slash_symbol ε (k.of_le two_le)]
    have d : fderiv ℝ (f+g) x = fderiv ℝ f x+fderiv ℝ g x :=
      ((((a.of_le two_le).differentiable (by norm_num)) x).hasFDerivAt.add
        (((a'.of_le two_le).differentiable (by norm_num)) x).hasFDerivAt).fderiv
    simp only [d,Pi.add_apply,ContinuousLinearMap.add_apply,map_add,Finset.sum_add_distrib]
    rw [add_add_add_comm,h,h',add_zero]
  smul_mem' := by
    rintro c f ⟨a,b,q⟩
    have s : c • f = fiberScale c ∘ f := rfl
    have k : ContDiff ℝ ∞ (c • f) := by
      rw [s]
      exact (fiberScale c).contDiff.comp a
    refine ⟨k,fun x i => ?_,(slash_harmonic ε _).mpr fun x => ?_⟩
    · rw [Pi.smul_apply,Pi.smul_apply,b,map_smul]
    have h := (slash_harmonic ε f).mp q x
    rw [slash_symbol ε (a.of_le two_le)] at h
    rw [slash_symbol ε (k.of_le two_le)]
    have d (v : Vec) : fderiv ℝ (c • f) x v = c • fderiv ℝ f x v := by
      have r : HasFDerivAt (c • f) ((fiberScale c).comp (fderiv ℝ f x)) x :=
        (fiberScale c).hasFDerivAt.comp x
          (((a.of_le two_le).differentiable (by norm_num)) x).hasFDerivAt
      rw [r.fderiv]
      rfl
    simp only [d,Pi.smul_apply,map_smul]
    rw [← Finset.smul_sum,← smul_add,h,smul_zero]

/-- A continuous twisted field is determined by its values on the cell. -/
theorem cell_determines {f : Vec → Fiber} (h : Continuous f) (p : periodicColor f)
    (z : ∀ᵐ x ∂volume.restrict (univ.pi fun _ : Fin 4 => Ico (0:ℝ) 1), f x = 0) : f = 0 := by
  have m : MeasurableSet (univ.pi fun _ : Fin 4 => Ico (0:ℝ) 1) :=
    MeasurableSet.pi (Set.to_countable _) fun _ _ => measurableSet_Ico
  have a : ∀ᵐ x ∂(volume : Measure Vec), (fun x => ‖f x‖) x = 0 := by
    have inv (l : Lattice) (x : Vec) : ‖f (l +ᵥ x)‖ = ‖f x‖ :=
      lattice_invariant (f:=fun x => ‖f x‖) (fun x i => by
        change ‖f (x+e i)‖ = ‖f x‖
        rw [p x i,LinearIsometry.norm_map]) l x
    have k := (ae_restrict_iff' m).mp z
    have t : ∀ l : Lattice, ∀ᵐ x ∂(volume : Measure Vec),
        l +ᵥ x ∈ (univ.pi fun _ : Fin 4 => Ico (0:ℝ) 1) → f (l +ᵥ x) = 0 :=
      fun l => (measurePreserving_vadd l volume).quasiMeasurePreserving.ae k
    filter_upwards [ae_all_iff.mpr t,unit_domain.ae_covers] with x hx ⟨l,hl⟩
    change ‖f x‖ = 0
    rw [← inv l x,hx l hl,norm_zero]
  have b := (Continuous.ae_eq_iff_eq volume h.norm continuous_const).mp a
  funext x
  exact norm_eq_zero.mp (congrFun b x)

end XuGap.MagneticKernel
end
#print axioms XuGap.MagneticKernel.smoothKernel
#print axioms XuGap.MagneticKernel.cell_determines
