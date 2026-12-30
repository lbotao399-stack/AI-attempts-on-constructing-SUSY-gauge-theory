import FdRegIterated
import FdRegVectors

/-!
# A scalar coefficient against an ordinary or target bra is determined locally
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue InsertionEstimate WordEstimate ChiralValues
open scoped NNReal
open WordShift OsReflection GapWords
namespace FieldReconstruction
variable {T : Theory} {I : Type} {n : ℕ} {a b : I} {K : I → I → ℂ} {E : I → T.H}
variable {g p q : (Fin n → E4) → ℂ} {X W : Set (Fin n → E4)}
variable {Z : ((Fin n → E4) × (Fin n → E4)) → ℂ} {u : (Fin n → Test) → I}

open OSInsertion

theorem read_point (r : ∀ i j, ⟪E i,E j⟫_ℂ = K i j) (d : RegularPair K b g u W Z)
    (m : WordMode W u b g p a) {x : Fin n → E4} {v : T.H} (s : Sampled (T := T) E W u x v) :
    ⟪E a,v⟫_ℂ = testedRow Z p x := by
  obtain ⟨f,o,l,t⟩ := s
  obtain ⟨cp,hp⟩ := mode_weight d m
  apply tendsto_nhds_unique ((tendsto_const_nhds (x := E a)).inner t)
  refine (limit_avg d.compact l (row_continuous d.compact d.pair cp hp)).congr fun j => ?_
  obtain ⟨cq,hq⟩ := mode_weight d (box_mode (o j))
  rw [r,d.value _ _ _ _ m (box_mode (o j)),pair_fubini d.compact d.pair cp hp cq hq,box_mean]

theorem integrate_point {Y : (Fin n → E4) → T.H} (k : IsCompact X)
    (y : ContinuousOn Y X) (c : Continuous p) (h : Function.support p ⊆ X) :
    Integrable (fun x => p x • Y x) := by
  refine (integrableOn_iff_integrable_of_support_subset (s := X) ?_).mp
    ((c.continuousOn.smul y).integrableOn_compact k)
  intro x hx
  exact h (show p x ≠ 0 from fun j => hx (by simp [j]))

theorem read_smeared (r : ∀ i j, ⟪E i,E j⟫_ℂ = K i j) (d : RegularPair K b g u W Z)
    {Y : (Fin n → E4) → T.H} (s : ∀ x ∈ X, Sampled (T := T) E W u x (Y x))
    (m : WordMode W u b g p a) {c : I} (o : WordMode W u b g q c)
    (h : Function.support q ⊆ X) (i : Integrable (fun x => q x • Y x)) :
    ⟪E a,E c⟫_ℂ = ⟪E a,∫ x, q x • Y x⟫_ℂ := by
  obtain ⟨cp,hp⟩ := mode_weight d m
  obtain ⟨cq,hq⟩ := mode_weight d o
  rw [r,d.value _ _ _ _ m o,pair_fubini d.compact d.pair cp hp cq hq,← integral_inner i]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [inner_smul_right]
  by_cases z : q x = 0
  · simp [z]
  rw [read_point (T := T) r d m (s x (h z))]

#print axioms FieldReconstruction.read_point
#print axioms FieldReconstruction.integrate_point
#print axioms FieldReconstruction.read_smeared
end FieldReconstruction
