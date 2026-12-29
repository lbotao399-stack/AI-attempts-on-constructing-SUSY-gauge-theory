import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.Data.Fintype.Powerset

/-! Finite weighted record algebra for the intersection gas. Distinct output
records are summed absolutely. Products can retain a union of supports, a union
of covering balls, and other finite multiplicative data. -/
noncomputable section
namespace XuGap.Sprint23.Records
open Finset
variable {G R : Type*} [CommMonoid G] [Fintype G] [NormedCommRing R]

class Cost (G : Type*) [CommMonoid G] where
  wt : G → ℝ
  pos : ∀ g, 0 < wt g
  one : wt 1 = 1
  mul : ∀ g h, wt (g*h) ≤ wt g * wt h

open Cost
variable [Cost G]

def mass (f : MonoidAlgebra R G) : ℝ := ∑ g : G, wt g * ‖f g‖

theorem mass_single (g : G) (r : R) :
    mass (MonoidAlgebra.single g r) = wt g * ‖r‖ := by
  classical
  unfold mass
  rw [sum_eq_single g]
  · simp [MonoidAlgebra.single_apply]
  · intro h _ hh
    simp [MonoidAlgebra.single_apply, Ne.symm hh]
  · simp

theorem mass_mul (f k : MonoidAlgebra R G) : mass (f*k) ≤ mass f * mass k := by
  classical
  let F := fun g h t : G => if g*h = t then f g*k h else 0
  have hf (t : G) : (f*k) t = ∑ g : G, ∑ h : G, F g h t := by
    rw [MonoidAlgebra.mul_apply, Finsupp.sum_fintype _ _ (by intro i; simp)]
    exact sum_congr rfl fun _ _ => Finsupp.sum_fintype _ _ (by intro i; simp)
  have he (g h : G) : (∑ t : G, wt t * ‖F g h t‖) ≤ wt g * ‖f g‖ * (wt h * ‖k h‖) := by
    rw [sum_eq_single (g*h)]
    · simp only [F, if_true]
      exact (mul_le_mul (Cost.mul g h) (norm_mul_le _ _) (norm_nonneg _)
        (mul_pos (pos _) (pos _)).le).trans_eq (by ring)
    · intro t _ ht
      simp [F, Ne.symm ht]
    · simp
  calc
    _ ≤ ∑ t : G, ∑ g : G, ∑ h : G, wt t * ‖F g h t‖ := by
      unfold mass
      refine sum_le_sum fun t _ => ?_
      rw [hf]
      simp only [← mul_sum]
      exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
        (sum_le_sum fun _ _ => norm_sum_le _ _)) (pos t).le
    _ = ∑ g : G, ∑ h : G, ∑ t : G, wt t * ‖F g h t‖ := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ ∑ g : G, ∑ h : G, wt g * ‖f g‖ * (wt h * ‖k h‖) :=
      sum_le_sum fun g _ => sum_le_sum fun h _ => he g h
    _ = _ := by simp only [mass, ← mul_sum, ← sum_mul]

def recordNorm : RingNorm (MonoidAlgebra R G) where
  toFun := mass
  map_zero' := by simp [mass]
  add_le' := by
    intro f k
    unfold mass
    rw [← sum_add_distrib]
    refine sum_le_sum fun g _ => ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le (f g) (k g)) (pos g).le
  neg' := by
    intro f
    change (∑ g : G, wt g * ‖-f g‖) = mass f
    simp [mass]
  mul_le' := mass_mul
  eq_zero_of_map_eq_zero' := by
    intro f h
    apply Finsupp.ext
    intro g
    have hg : wt g * ‖f g‖ ≤ mass f :=
      single_le_sum (f := fun t => wt t * ‖f t‖) (fun t _ =>
        mul_nonneg (pos t).le (norm_nonneg _)) (mem_univ g)
    exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right (hg.trans_eq h) (pos g))

scoped instance normed : NormedCommRing (MonoidAlgebra R G) where
  __ := (recordNorm (R := R) (G := G)).toNormedRing
  __ := inferInstanceAs (CommRing (MonoidAlgebra R G))

theorem norm_mass (f : MonoidAlgebra R G) : ‖f‖ = mass f := rfl

scoped instance unitNorm [NormOneClass R] : NormOneClass (MonoidAlgebra R G) where
  norm_one := by rw [norm_mass, MonoidAlgebra.one_def, mass_single, Cost.one, norm_one, mul_one]

scoped instance algebra [NormedAlgebra ℝ R] : NormedAlgebra ℝ (MonoidAlgebra R G) where
  norm_smul_le := by
    intro c f
    change (∑ g : G, wt g * ‖c • f g‖) ≤ ‖c‖ * mass f
    simp only [mass, norm_smul, mul_sum, mul_left_comm _ ‖c‖]
    exact le_rfl

scoped instance complete [NormedAlgebra ℝ R] [FiniteDimensional ℝ R] :
    CompleteSpace (MonoidAlgebra R G) := by
  letI : FiniteDimensional ℝ (MonoidAlgebra R G) :=
    (Finsupp.linearEquivFunOnFinite ℝ R G).symm.finiteDimensional
  exact FiniteDimensional.complete ℝ _

end XuGap.Sprint23.Records
#print axioms XuGap.Sprint23.Records.Cost
#print axioms XuGap.Sprint23.Records.mass
#print axioms XuGap.Sprint23.Records.mass_single
#print axioms XuGap.Sprint23.Records.mass_mul
#print axioms XuGap.Sprint23.Records.recordNorm
#print axioms XuGap.Sprint23.Records.normed
#print axioms XuGap.Sprint23.Records.norm_mass
#print axioms XuGap.Sprint23.Records.unitNorm
#print axioms XuGap.Sprint23.Records.algebra
#print axioms XuGap.Sprint23.Records.complete
