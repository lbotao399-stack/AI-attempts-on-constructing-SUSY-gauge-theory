import PositiveMass.Panels
import PositiveMass.Profile
import OrderedMass.Factors

/-! A finite bound for the entire renormalized field on each panel. -/
noncomputable section
namespace PositiveMass
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Compact LatticeDag.Ordered
variable {tr : Trajectory} {R : Renormalization tr} {D : Notes tr} {i N n B k : ℕ}
variable {z : ℕ → ℕ → Label → Test → ℂ} {w : Word} {η : ℝ}
open OrderedMass

theorem fixed_smear (R : Renormalization tr) (i N B : ℕ) {W : Label}
    (hw : W ∈ Label.dim n) : Box (R.smear i N W '' tests n B) := by
  have he : R.smear i N W = fun f =>
      ∑ x, (tr.a N ^ 4 : ℂ) • ∑ γ ∈ (R.ren i N W).support,
        profile γ f (tr.pos i N x) • fun U => polyAt (tr.a N) U x (R.ren i N W γ) := by
    funext f U
    simp [Renormalization.smear, Finsupp.sum, Finset.sum_apply]
  rw [he]
  apply finite_sum
  intro x _
  let F := fun γ f => profile γ f (tr.pos i N x) •
    fun U : Config (tr.size i N) => polyAt (tr.a N) U x (R.ren i N W γ)
  have hb : ∀ γ ∈ (R.ren i N W).support, Box (F γ '' tests n B) := by
    intro γ hg
    refine ((disk B).scale (point (fun U : Config (tr.size i N) =>
      polyAt (tr.a N) U x (R.ren i N W γ)))).mono ?_
    rintro _ ⟨f,hf,rfl⟩
    exact ⟨_, (profile_norm γ f (tr.pos i N x)).trans (hf _ (used_order hw hg)),_,rfl,rfl⟩
  refine ((point (tr.a N ^ 4 : ℂ)).scale
    (finite_sum (R.ren i N W).support F hb)).mono ?_
  rintro _ ⟨f,hf,rfl⟩
  exact ⟨_,rfl,_,⟨f,hf,rfl⟩,rfl⟩

def labelMap (R : Renormalization tr) (i N : ℕ) (f : Test) :
    Label →ₗ[ℂ] (Config (tr.size i N) → Obs (tr.size i N)) where
  toFun V := R.smear i N V f
  map_add' V W := smear_add_left R i N V W f
  map_smul' c V := smear_smul_left R i N c V f

theorem smear_box (R : Renormalization tr) (i N n B : ℕ) :
    Box ((fun p : Mark => R.smear i N p.1 p.2) '' panel n B) :=
  universal (labelMap R i N) fun _ hw => fixed_smear R i N B (basis_mem hw)

#print axioms PositiveMass.fixed_smear
#print axioms PositiveMass.labelMap
#print axioms PositiveMass.smear_box

end PositiveMass
end
