import XuGap.GraphResolvent

/-!
# The bicommutant of affiliated field closures on the common core
-/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} {N S : Module.End ℂ D} {t u : ℝ}
    {R U : H →L[ℂ] H}

variable [CompleteSpace H]

/-- Bounded local operators are in the bicommutant of the generating
closed fields. Both R and its adjoint must leave the closed graphs invariant. -/
def GeneratedByFields (fields : Set (Module.End ℂ D)) (U : H →L[ℂ] H) : Prop :=
  ∀ R : H →L[ℂ] H,
    (∀ F ∈ fields, PreservesGraph R F ∧ PreservesGraph (ContinuousLinearMap.adjoint R) F) →
      Commute R U

def LocalCore (fields : Set (Module.End ℂ D)) (A : Module.End ℂ D) : Prop :=
  ∃ U : H →L[ℂ] H, GeneratedByFields fields U ∧ ∀ x : D, U x = A x

theorem CoreInverse.commute (r : CoreInverse S t R) (s : CoreSkew S)
    (d : DenseRange fun x : D => (corePencil (-S) t x : H))
    {A : Module.End ℂ D} (e : Commute R U) (h : ∀ x : D, U x = A x) :
    Commute S A := by
  show S * A = A * S
  ext x
  have g : (corePencil S t (A x) : H) = U (corePencil S t x) := by
    apply r.injective (r.adjoint s d)
    rw [r.inverse,← ContinuousLinearMap.mul_apply,e.eq,ContinuousLinearMap.mul_apply,r.inverse,h]
  rw [h] at g
  replace g := Subtype.ext g
  simp only [corePencil,LinearMap.add_apply,LinearMap.smul_apply,Module.End.one_apply,
    map_add,map_smul,add_right_inj] at g
  exact congrArg Subtype.val g

theorem EnergyRegular.locality (a : PowerCore N) (b : EnergyRegular N S)
    (s : CoreSkew S) {fields : Set (Module.End ℂ D)} {A : Module.End ℂ D}
    (h : ∀ F ∈ fields, SmoothSmear N F ∧ Commute S F)
    (k : LocalCore fields A) : Commute S A := by
  obtain ⟨t,ht,d,j⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((b.dense a s 0).and (b.neg.dense a s.neg 0))).exists
  simp only [pow_zero,Module.End.one_apply] at d j
  obtain ⟨R,r⟩ := s.inverse ht d
  obtain ⟨U,u,l⟩ := k
  refine r.commute s j (u R ?_) l
  intro F hf
  obtain ⟨f,e⟩ := h F hf
  exact ⟨r.preserves a b s f e,(r.adjoint s j).preserves a b.neg s.neg f e.neg_left⟩

#print axioms XuGap.CoreInverse.commute
#print axioms XuGap.EnergyRegular.locality

end XuGap
