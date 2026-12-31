import SectorGap.DipoleForm

/-!
# Fixed rows and a single column

A column of zero length has zero pairing against all targets.
This also covers a target lying entirely in the null space.
-/

noncomputable section
open scoped ComplexConjugate
open GoT LatticeGap LatticeDag.FieldNodes
namespace SectorGap.Dipole

variable {ι : Type} [Fintype ι]

def total (K : Form) (u : ι → Label) : ℝ := ∑ i, (K (u i) (u i)).re

def cross (K : Form) (u v : ι → Label) : ℂ := ∑ i, K (u i) (v i)

def loss (K : Form) (u v : ι → Label) (z : ℂ) : ℝ :=
  total K u - 2 * (conj z * cross K u v).re + Complex.normSq z * total K v

structure Model (S : Schwinger) (G : Points) (o : Ops) (M : Mixture) : Prop where
  built : Built S G o M
  points : PointClauses S G o
  rot : RotationClauses G o
  refl : ReflectionClauses S G o
  trans : TranslationClause G

namespace Model
variable {S : Schwinger} {G : Points} {o : Ops} {M : Mixture} (H : Model S G o M)
include H

theorem nonneg (u : ι → Label) : 0 ≤ total (kernel G o) u :=
  Finset.sum_nonneg fun _ _ => positive H.built H.refl _

theorem vanishes (u : ι → Label) :
    total (kernel G o) u = 0 ↔ ∀ i, M.read (u i) = 0 := by
  rw [total,Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => positive H.built H.refl _)]
  simp only [Finset.mem_univ,forall_true_left,at_zero H.built H.points H.rot H.refl H.trans]

theorem singular (u v : ι → Label) (h : total (kernel G o) v = 0) :
    cross (kernel G o) u v = 0 :=
  Finset.sum_eq_zero fun i _ => right_zero H.built H.refl ((H.vanishes v).mp h i) _

theorem expansion (u v : ι → Label) (z : ℂ) :
    loss (kernel G o) u v z = total (kernel G o) (fun i => u i - z • v i) := by
  simp only [loss,total,cross,residual H.built H.refl,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,Finset.mul_sum,Complex.re_sum]

theorem loss_nonneg (u v : ι → Label) (z : ℂ) : 0 ≤ loss (kernel G o) u v z := by
  rw [H.expansion]; exact H.nonneg _

theorem loss_zero (u v : ι → Label) (z : ℂ) :
    loss (kernel G o) u v z = 0 ↔ ∀ i, M.read (u i) = z • M.read (v i) := by
  rw [H.expansion,H.vanishes]
  simp only [map_sub,map_smul,sub_eq_zero]

theorem coefficient {u v : ι → Label} {z : ℂ} (h : ∀ i, M.read (u i) = z • M.read (v i)) :
    cross (kernel G o) u v = z * total (kernel G o) v := by
  rw [cross,total,Complex.ofReal_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  have a : M.read (u i - z • v i) = 0 := by rw [map_sub,map_smul,h,sub_self]
  have b := right_zero H.built H.refl a (v i)
  rw [hermitian H.built H.refl (u i - z • v i) _,map_eq_zero,left,sub_eq_zero] at b
  rw [b]
  obtain ⟨q,d⟩ := real_square H.built H.refl (v i)
  change z * reading G o (v i) = z * ((reading G o (v i)).re : ℂ)
  rw [d,Complex.ofReal_re]

end Model
end SectorGap.Dipole

#print axioms SectorGap.Dipole.Model.nonneg
#print axioms SectorGap.Dipole.Model.vanishes
#print axioms SectorGap.Dipole.Model.singular
#print axioms SectorGap.Dipole.Model.expansion
#print axioms SectorGap.Dipole.Model.loss_nonneg
#print axioms SectorGap.Dipole.Model.loss_zero
#print axioms SectorGap.Dipole.Model.coefficient
