import PositiveMass.Offsets
import OrderedMass.Raw

/-! Uniform control of both genuine word insertions with every slot in place. -/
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

theorem subtract_box {A : Type} [Ring A] [Algebra ℂ A] {F : Mark → A}
    (hz : LocalScalar z) (i N : ℕ) (hf : Box (F '' panel n B)) :
    Box ((fun p : Mark => F p - z i N p.1 p.2 • (1 : A)) '' panel n B) := by
  refine (hf.add ((hz i N n B).scale (point (-(1:A))))).mono ?_
  rintro _ ⟨p,hp,rfl⟩
  exact ⟨_,⟨p,hp,rfl⟩,_,⟨_,⟨p,hp,rfl⟩,_,rfl,rfl⟩,by simp only [smul_neg,sub_eq_add_neg]⟩

theorem plain_box (R : Renormalization tr) (hz : LocalScalar z) (i N n B k : ℕ) :
    Box (wordObs R z i N '' rows n B k) := by
  have hf : Box (plainFactor R z i N '' panel n B) :=
    subtract_box hz i N (smear_box R i N n B)
  apply (products _ hf k).mono
  rintro _ ⟨w,hw,rfl⟩
  exact ⟨w,hw,(plain_obs R z i N w).symm⟩

theorem operator_box (R : Renormalization tr) (hz : LocalScalar z) (i N n B : ℕ) :
    Box (operator R z i N '' panel n B) := by
  let O := LatticeDag.Ordered.order (n := tr.size i N) |>.compLeft (Config (tr.size i N))
  have h := (smear_box R i N n B).image O
  rw [Set.image_image] at h
  apply (subtract_box hz i N h).mono
  rintro _ ⟨p,hp,rfl⟩
  refine ⟨p,hp,?_⟩
  funext U
  simp only [operator, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, Algebra.algebraMap_eq_smul_one]
  rfl

theorem ordered_box (R : Renormalization tr) (hz : LocalScalar z) (i N n B k : ℕ) :
    Box (product R z i N '' rows n B k) :=
  products _ (operator_box R hz i N n B) k

#print axioms PositiveMass.subtract_box
#print axioms PositiveMass.plain_box
#print axioms PositiveMass.operator_box
#print axioms PositiveMass.ordered_box

end PositiveMass
end
