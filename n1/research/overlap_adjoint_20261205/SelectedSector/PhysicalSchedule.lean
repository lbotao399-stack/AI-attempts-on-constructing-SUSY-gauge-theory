import SelectedSector.MeshLimits
import SelectedSector.GaugeFit

/-! The A sequence uses one displacement, one collar slope and one
family of depths. The unique fit can still depend on the physical
box. The marginal-correction bounds enter through OriginalFit. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

variable {D K : Type*} {p : Filter D} {c : D → Filter K}

structure Schedule (p : Filter D) (c : D → Filter K) where
  index : D → ℕ
  large : Tendsto index p atTop
  mesh : K → Mesh
  constant : ∀ u v, (mesh u).n₀ = (mesh v).n₀ ∧ (mesh u).oldRatio = (mesh v).oldRatio
  common : ∀ d e, c d = c e
  depth : ∀ d, Tendsto (fun t => (mesh t).oldDepth) (c d) atTop
  onset : ∀ d, Tendsto (fun t => ((mesh t).N:ℝ)^(mesh t).θ) (c d) atTop
  x : ℝ
  δ : ℝ
  κ : ℝ
  fit : D → ∀ t, Tuning (mesh t).oldDepth x δ κ

variable (A : Schedule p c)

def Schedule.stage (d : D) (t : K) :=
  (A.mesh t).stage (A.index d) (A.fit d t).bare (A.fit d t).bare_pos.le

theorem Schedule.geometry (d : D) (t : K) :
    (A.stage d t).reference.spacing * (A.stage d t).reference.geometry.n = (3:ℝ)^(A.index d) :=
  (A.mesh t).side _

theorem Schedule.large_side :
    Tendsto (fun d => (3:ℝ)^(A.index d)) p atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 3)).comp A.large

theorem Schedule.common_mass (d e : D) (t : K) :
    (A.stage d t).mass = (A.stage e t).mass := rfl

theorem Schedule.tuned (d : D) (t : K) :
    0 < (A.stage d t).mass ∧
    (A.stage d t).mass / (A.stage d t).reference.spacing = (A.mesh t).rho ∧
    ((A.stage d t).reference.beta:ℂ) + 2*(A.κ:ℂ) =
      (A.fit d t).beta (Fin.last (A.mesh t).oldDepth) := by
  refine ⟨residual_mass_pos _ (A.mesh t).physical.2.2.1,residual_physical_mass _,?_⟩
  change (((A.fit d t).bare:ℝ):ℂ) + _ = _
  rw [Tuning.bare,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_ofNat,sub_add_cancel]
  exact Complex.ext rfl (by rw [Complex.ofReal_im,Tuning.real])

theorem Schedule.limit (d : D) :
    Tendsto (fun t => (A.stage d t).reference.spacing) (c d) (𝓝 0) ∧
    Tendsto (fun t => (A.stage d t).mass / (A.stage d t).reference.spacing) (c d) (𝓝 0) ∧
    Tendsto (fun t => (A.stage d t).mass) (c d) (𝓝 0) := by
  have h := Mesh.limit_spacing (A.depth d)
  have k := Mesh.limit_rho (A.onset d)
  refine ⟨h,k.congr' (Eventually.of_forall fun t => (A.tuned d t).2.1.symm),?_⟩
  simpa only [zero_mul] using h.mul k

#print axioms XuGap.SelectedSector.Schedule
#print axioms XuGap.SelectedSector.Schedule.stage
#print axioms XuGap.SelectedSector.Schedule.geometry
#print axioms XuGap.SelectedSector.Schedule.large_side
#print axioms XuGap.SelectedSector.Schedule.common_mass
#print axioms XuGap.SelectedSector.Schedule.tuned
#print axioms XuGap.SelectedSector.Schedule.limit
end XuGap.SelectedSector
