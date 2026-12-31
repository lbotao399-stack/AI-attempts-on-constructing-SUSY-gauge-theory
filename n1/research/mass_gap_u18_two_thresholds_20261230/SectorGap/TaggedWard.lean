import SectorGap.StressProfile
import SectorGap.TaggedStress
import SectorGap.MeasuredSlot

/-!
# The original fixed-margin Ward law on the registered Hilbert space

We use the SYM stress charge on each allowed profile. The radius
threshold depends only on the compact test. The identity coordinate
of the spectator is kept through both orders of the commutator.
-/

noncomputable section
open MeasureTheory GoT GoT.Ward XuGap XuGap.NativeSchwartz
open scoped ComplexConjugate
namespace SectorGap
open GoT.WardLib GoT.WardLib.ModelCharges GoT.WardLib.StressCharge

variable {T : Theory}

set_option maxHeartbeats 1300000 in
theorem fixed_margin (h : SYM T) (M : Model T) (unit : M.c = 1) :
    ActualOriginalStressWard (Z:=M.Z) (fun j => (false,upperStress (fzStress M.F 2) j 0)) := by
  rintro ⟨p,v⟩ g hg
  obtain ⟨⟨V,z⟩,rfl⟩ := Submodule.Quotient.mk_surjective _ v
  obtain ⟨ρ,hρ⟩ := WardProof.inDiamond_of_compact g hg
  refine ⟨max 0 ρ,le_max_left _ _,?_⟩
  intro r hr hr' η _ ht hv φ _ hp hx f hf j
  have hc := Profile.support ht hx hf
  let w := realSpaceTest f hc
  have law := h.stress_charge j (part T p V) g w ρ 1 (2*r) hρ
    (by linarith [le_max_right (0:ℝ) ρ]) (Profile.charge hr ht hv hp hf hc)
  let B := (M.Z.fields.smear (p,lab T V z) g).act
  let X := M.Z.fields.hookOperator (false,upperStress (fzStress M.F 2) j 0) f
  let P := M.Z.fields.raisedP j
  have hb (y) : low M (B y) = T.field (part T p V) g (low M y) +
      ((if p then 0 else z) * ∫ x, g x) • low M y :=
    Subtype.ext ((ModelPinned.smear_pinned M p V z g hg y (low M y) rfl).trans (by rw [ext_apply]))
  have hu (y) : low M (X y) = T.field (T.momentumDensity j) w (low M y) :=
    Subtype.ext (Profile.density h M unit j f hc y)
  have ht' (y) : low M (P y) = T.U.P j (low M y) := Subtype.ext (raised h M j y)
  change (X-P)*B = B*(X-P)
  rw [sub_mul,mul_sub]
  apply LinearMap.ext
  intro x
  have k := congrArg (fun E : Module.End ℂ T.U.smooth => E (low M x)) law
  simp only [LinearMap.sub_apply,Module.End.mul_apply] at k
  have d : low M (X (B x)) - low M (B (X x)) = low M (P (B x)) - low M (B (P x)) := by
    simp only [hb,hu,ht',map_add,map_smul]
    rw [add_sub_add_right_eq_sub,add_sub_add_right_eq_sub,k]
  have e : low M (X (B x)) - low M (P (B x)) = low M (B (X x)) - low M (B (P x)) := by
    rw [← sub_eq_zero,sub_sub_sub_comm,d,sub_self]
  exact Subtype.ext (congrArg (fun y : T.U.smooth => (y : T.H)) e)

namespace Continuum
open CompactChart

variable (A : Continuum T) (h : SYM T) {q : ℂ}

/-- The compact chart already contains the data of each tagged label.
The charge phase and the identity coordinate are both retained. -/
def labels (hq : q ≠ 0) : Tagged.Labels (Units.chart hq (chart A.M h)) where
  name := A.M.label
  grade := by rintro ⟨p,v⟩; exact A.M.parity (p,v)
  real := real_tests A.M h
  all := all_tests A.M h
  sign := A.Fr.P.sign
  test f := A.Fr.P.test f.val

theorem measured_ward (hq : q ≠ 0) :
    ActualOriginalStressWard (Z:=A.M.Z) (fun j =>
      (false,upperStress (fzStress (Units.multiplet hq (fields A.M h)) 2) j 0)) :=
  fixed_margin h A.M A.currentUnit

theorem original_normalized (hq : q ≠ 0) :
    ActualNormalizedChart (A.labels h hq).faithful 2
      ((A.labels h hq).dagger (WardProof.FieldsModel.st h)) :=
  (A.labels h hq).normalized _ (A.conjugate h) (A.measured_ward h hq)

end Continuum
end SectorGap

#print axioms SectorGap.fixed_margin
#print axioms SectorGap.Continuum.labels
#print axioms SectorGap.Continuum.measured_ward
#print axioms SectorGap.Continuum.original_normalized
