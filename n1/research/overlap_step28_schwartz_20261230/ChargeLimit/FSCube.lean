import ChargeLimit.FSGrid

/-! A fixed cube in period units. Only its null boundary can be ambiguous along the odd and even periods. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.FiniteScreen

open Annulus (axis index cell boxes lead)
open Screening (mesh mesh_pos)
open Propagator (label momentum)
open VectorLoop (unitDir)
open Infrared (curve rad ratio omega)
variable {i j : Fin 4} {r s t h C D : ℝ} {x y u v : Space}
variable {N : ℕ+} {k : Lattice N}

def closedCube := {x : Space | ∀ a, |x a| ≤ 1/2}
def openCube := {x : Space | ∀ a, |x a| < 1/2}

lemma closed_meas : MeasurableSet closedCube := by
  simp only [closedCube,Set.setOf_forall]
  exact MeasurableSet.iInter fun _ => measurableSet_le (by fun_prop) measurable_const

lemma open_meas : MeasurableSet openCube := by
  simp only [openCube,Set.setOf_forall]
  exact MeasurableSet.iInter fun _ => measurableSet_lt (by fun_prop) measurable_const

lemma cube_volume : volume closedCube = 1 := by
  let S : Set Dispersion.Momentum := Set.univ.pi (fun _ => Icc (-(1/2:ℝ)) (1/2))
  have hm : MeasurableSet S :=
    (measurableSet_pi (Set.countable_univ : (univ : Set (Fin 4)).Countable)).mpr
      (Or.inl fun _ _ => measurableSet_Icc)
  have he : closedCube = WithLp.ofLp ⁻¹' S := by
    ext x
    exact ⟨fun h a _ => abs_le.mp (h a),fun h a => abs_le.mpr (h a (mem_univ _))⟩
  rw [he,(PiLp.volume_preserving_ofLp (Fin 4)).measure_preimage hm.nullMeasurableSet]
  unfold S
  rw [volume_pi_pi]
  norm_num [Real.volume_Icc]

lemma open_volume : volume openCube = 1 := by
  let S : Set Dispersion.Momentum := Set.univ.pi (fun _ => Ioo (-(1/2:ℝ)) (1/2))
  have hm : MeasurableSet S :=
    (measurableSet_pi (Set.countable_univ : (univ : Set (Fin 4)).Countable)).mpr
      (Or.inl fun _ _ => measurableSet_Ioo)
  have he : openCube = WithLp.ofLp ⁻¹' S := by
    ext x
    simp [openCube,S,Set.mem_pi,abs_lt]
  rw [he,(PiLp.volume_preserving_ofLp (Fin 4)).measure_preimage hm.nullMeasurableSet]
  unfold S
  rw [volume_pi_pi]
  norm_num [Real.volume_Ioo]

lemma cube_ae : ∀ᵐ x : Space ∂volume, x ∈ openCube ∨ x ∉ closedCube := by
  have hs : openCube ⊆ closedCube := fun _ h a => (h a).le
  have he : volume (closedCube \ openCube) = 0 := by
    rw [measure_sdiff hs open_meas.nullMeasurableSet (by rw [open_volume]; simp),
      cube_volume,open_volume,tsub_self]
  rw [ae_iff]
  convert he using 2
  ext x
  simp [and_comm]

end ChargeLimit.FiniteScreen
