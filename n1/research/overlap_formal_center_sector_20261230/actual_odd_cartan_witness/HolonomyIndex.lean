import OddGateway

/-! Constancy of the integer trace index on connected safe families.
Neither zero-mode counts nor source functionals are identified by this result. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat YM.CF.BZ
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

variable {N : Side}

theorem zrot_cont : Continuous zrot := by
  have m : Continuous zrotMat := by
    refine continuous_matrix fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp only [zrotMat] <;> fun_prop
  exact (m.subtype_mk zrot_unitary).subtype_mk zrot_det

theorem magnetic_cont (N : Side) (l : Label) : Continuous (magnetic N l) := by
  refine continuous_pi fun e => zrot_cont.comp (show Continuous
    (fun α => angle (N:=N) l α e) from ?_)
  unfold angle
  fun_prop

theorem index_family {X : Type} [TopologicalSpace X] [PreconnectedSpace X]
    (e : Order N) (u : X → Bkg N) (cont : Continuous u)
    (cap : ∀ t, PlaqBound matter (u t) (1/60)) (s t : X) :
    chiralDifference e (u s) = chiralDifference e (u t) := by
  have safe : ∀ U ∈ Set.range u, Safe (physicalFrame U).H := by
    rintro _ ⟨x,rfl⟩
    exact band matter _ _ (cap x)
  have d := (overlap_on _ safe).comp_continuous cont (fun x => Set.mem_range_self x)
  let P := twist (star (fieldU N axes))
  have pc : Continuous P := P.toAlgEquiv.toLinearMap.continuous_of_finiteDimensional
  have r : Continuous (fun x => (rotated axes (u x)).overlap) :=
    (pc.comp d).congr (fun x => rotate_D _ _ (cap x))
  have z : Continuous (fun x => chiralDifference e (u x)) := by
    apply Complex.isClosedEmbedding_intCast.isEmbedding.continuous_iff.mpr
    have tr := ((continuous_const (y:=spin N Slot grading)).mul
      ((continuous_const (y:=(1 : Op (Model N)))).sub r)).matrix_trace
    exact tr.congr (fun x => (native_trace_index _ _ (cap x)).symm)
  exact ((IsLocallyConstant.iff_continuous _).mpr z).apply_eq_of_preconnectedSpace _ _

theorem charged_holonomy (l : Label) (e : Order N) (hn : 20 ≤ N.val)
    (α δ : Axis → ℝ) : chargedIndex N l α = chargedIndex N l δ := by
  have r := index_family e (magnetic N l) (magnetic_cont N l)
    (fun v => magnetic_cap N l v hn) α δ
  change chiralDifference e (fun u => zrot (angle l α u)) =
    chiralDifference e (fun u => zrot (angle l δ u)) at r
  rw [charged_chiral_difference _ (magnetic_cap N l α hn),
    charged_chiral_difference _ (magnetic_cap N l δ hn)] at r
  unfold chargedIndex
  omega

theorem minimal_from_one_residue (l : Label) (e : Order N) (hn : 20 ≤ N.val)
    (α δ : Axis → ℝ) (res : ∃ k : ℤ, chargedIndex N l δ = 1 + 2*k)
    (upper : chargedCount N l α ≤ 2) :
    chargedCount N l α = 1 ∧ kernelDim (magnetic N l α) 0 = 2 := by
  obtain ⟨k,hk⟩ := res
  have idx := (charged_holonomy l e hn α δ).trans hk
  have parity : (chargedCount N l α : ℤ) % 2 = chargedIndex N l α % 2 :=
    charged_parity _ (magnetic_cap N l α hn) e
  rw [magnetic_count _ _ _ hn]
  omega

#print axioms zrot_cont
#print axioms magnetic_cont
#print axioms index_family
#print axioms charged_holonomy
#print axioms minimal_from_one_residue
end Actual1655.EvenFlux
