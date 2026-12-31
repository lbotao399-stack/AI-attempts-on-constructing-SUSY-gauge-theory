import AxialCurrent.Contract
import AxialCurrent.Transport
import MassScalar.Defect

/-! Rotation of the mixed tensor and recovery of the action on the same R. A difference in R itself is still allowed. -/

noncomputable section

open Filter Topology Set Function
open Complex Matrix GoT GoT.Theory GoT.WardLib LatticeGap LatticeGap.Xi
open LatticeDag LatticeDag.FieldNodes LatticeDag.Symmetry LatticeDag.Split
open LatticeDag.NameList LatticeDag.RingSplit Recon.Quarter
open LatticeDag.RingSplit.FreeModel (freeM)
open scoped SchwartzMap ComplexConjugate InnerProductSpace
open MeasureTheory LatticeDag.Action LatticeDag.Charges LatticeDag.WardLabels
open LatticeDag.Flow
open LatticeDag.Xi LatticeDag.Decay
namespace AxialCurrent

variable {T : Theory}

theorem rotate_scalar (cs : CurrentSpinT T) (sp : ChargeSpinT T) (A B : SL2) :
    T.rot (A,B) (scalar (source T)) = scalar (source T) := by
  calc
    _ = scalar (act A B (source T)) := by
      simp only [scalar,map_sub,transport_source cs sp]
    _ = _ := scalar_act ..

theorem rotate_axial (cs : CurrentSpinT T) (sp : ChargeSpinT T)
    (al : LabelAlgebraT T) (h : TwoT T) (m : MirrorLaw T)
    (A B : SL2) (j i k l) :
    T.rot (A,B) (axial T j i k l) = act A B (axial T) j i k l := by
  rw [recover al h m, act_add,act_insert]
  simp only [Pi.add_apply,insert,map_add,map_smul,rotate_scalar cs sp,transport_source cs sp]

theorem shuffle {V : Type*} [AddCommMonoid V] (f : Four V) :
    (∑ a, ∑ d, ∑ b, ∑ c, f b a c d) = ∑ b, ∑ a, ∑ c, ∑ d, f b a c d := by
  conv_lhs =>
    arg 2
    ext a
    rw [Finset.sum_comm]
    arg 2
    ext b
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]

theorem cancel_pair (A B : SL2) (x : Fin 2 → Fin 2 → T.L)
    (h : ∀ i l, ∑ a, ∑ d, ((A⁻¹).1 i a * (B⁻¹).1 l d) • x a d = 0)
    (u v) : x u v = 0 := by
  refine MassScalar.cancel_spin B (x u) (fun l => ?_) v
  refine MassScalar.cancel_spin A (fun a => ∑ d, (B⁻¹).1 l d • x a d) (fun i => ?_) u
  simpa only [Finset.smul_sum,smul_smul] using h i l

set_option maxHeartbeats 600000 in
theorem mix_defect (cs : CurrentSpinT T) (sp : ChargeSpinT T)
    (al : LabelAlgebraT T) (h : TwoT T) (m : MirrorLaw T)
    (A B : SL2) (j k i l) :
    mixedQ T i l (MassScalar.defect T A B j k) = 0 := by
  refine cancel_pair (T := T) A B (fun u v => mixedQ T u v (MassScalar.defect T A B j k))
    (fun u v => ?_) i l
  simp only [MassScalar.defect,map_sub,smul_sub,Finset.sum_sub_distrib]
  rw [← mix_rot sp, ← axial,rotate_axial cs sp al h m]
  apply sub_eq_zero.mpr
  simp only [act,pairAct,map_sum,map_smul,Finset.smul_sum,axial]
  symm
  rw [shuffle (fun b a c d =>
    ((A⁻¹).1 u a * (B⁻¹).1 v d) • (((A⁻¹).1 j b * (B⁻¹).1 k c) •
      mixedQ T a d (T.bi T.R b c)))]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  rw [smul_smul,smul_smul]
  congr 1
  ring

end AxialCurrent

#print axioms AxialCurrent.rotate_scalar
#print axioms AxialCurrent.rotate_axial
#print axioms AxialCurrent.shuffle
#print axioms AxialCurrent.cancel_pair
#print axioms AxialCurrent.mix_defect
