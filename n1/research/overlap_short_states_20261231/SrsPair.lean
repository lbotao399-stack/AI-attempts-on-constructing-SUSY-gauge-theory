import SrsClaim
import MtbEnd

/-!
# Compute the off-diagonal entry for two different positive-time tests
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace ShortSchedule

open MeanScaling SmoothProfiles LevelReadings
variable {m n : ℕ} {S : Schwinger} {G : Points} {o : Ops} {r x : ℕ → ℝ}

theorem single_positive (V : Label) (f : PositiveTest) : Positive [(V,f.f)] := by
  exact ⟨⟨by simpa using f.compact,by simp⟩,by simpa using f.pos⟩

theorem reflected (o : Ops) (V : Label) (f : Test) :
    Reflected o [(V,f)] [(o.star V,FieldNodes.theta f)] := by
  refine List.Forall₂.cons ⟨rfl,fun x => ?_⟩ .nil
  rw [theta_apply,FieldNodes.flip_flip]

theorem scalar_eq (K : Space S o) (W V : Label) (f g : PositiveTest) :
    ⟪K.cls [(W,f.f)],K.cls [(V,g.f)]⟫_ℂ = scalar S o W V f.f g.f := by
  rw [K.inner_cls _ _ _ (single_positive W f) (single_positive V g) (reflected o _ _)]
  unfold FieldNodes.val scalar
  apply congrArg₂ (S 2)
  · funext i
    fin_cases i <;> rfl
  · funext i
    fin_cases i <;> rfl

theorem time_pair (f g : PositiveTest) :
    TimeOrdered ![FieldNodes.theta f.f,g.f] := by
  refine pair_ordered (theta_compact f.compact) g.compact fun x hx y hy => ?_
  have a := f.pos _ (theta_supp hx)
  rw [FieldNodes.flip_zero] at a
  exact (neg_pos.mp a).trans (g.pos _ hy)

def rescale {r : ℝ} (hr : 0 < r) (f : PositiveTest) : PositiveTest where
  f := move r 0 f.f
  compact := move_compact hr 0 f.compact
  pos x hx := by
    have z := f.pos _ (move_support hr 0 _ hx)
    simp only [zero_smul,sub_zero,PiLp.smul_apply,smul_eq_mul] at z
    simpa [hr.ne'] using mul_pos hr z

#print axioms ShortSchedule.single_positive
#print axioms ShortSchedule.reflected
#print axioms ShortSchedule.scalar_eq
#print axioms ShortSchedule.time_pair
#print axioms ShortSchedule.rescale
end ShortSchedule
