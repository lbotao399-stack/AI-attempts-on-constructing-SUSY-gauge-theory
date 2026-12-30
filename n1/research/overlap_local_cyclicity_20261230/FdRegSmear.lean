import FdRegRead

/-!
# The original word is the Bochner integral of its separated point vectors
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

theorem vector_smear (r : ∀ i j, ⟪E i,E j⟫_ℂ = K i j) (d : RegularPair K b g u W Z)
    {Y : (Fin n → E4) → T.H} (s : ∀ x ∈ X, Sampled (T := T) E W u x (Y x))
    (m : WordMode W u b g p a) (h : Function.support p ⊆ X)
    (i : Integrable (fun x => p x • Y x)) : E a = ∫ x, p x • Y x := by
  let v := E a - ∫ x, p x • Y x
  have z (w : I) (q : (Fin n → E4) → ℂ) (o : WordMode W u b g q w) : ⟪E w,v⟫_ℂ = 0 := by
    unfold v
    rw [inner_sub_right,read_smeared (T := T) r d s o m h i,sub_self]
  have k (x : Fin n → E4) (hx : x ∈ X) : ⟪v,Y x⟫_ℂ = 0 := by
    obtain ⟨f,o,-,t⟩ := s x hx
    apply inner_eq_zero_symm.mp
    refine tendsto_nhds_unique (t.inner (tendsto_const_nhds (x := v))) ?_
    exact tendsto_const_nhds.congr fun j => (z _ _ (box_mode (o j))).symm
  have c : ⟪v,∫ x, p x • Y x⟫_ℂ = 0 := by
    rw [← integral_inner i]
    apply integral_eq_zero_of_ae
    refine Eventually.of_forall fun x => ?_
    change ⟪v,p x • Y x⟫_ℂ = 0
    by_cases e : p x = 0
    · simp [e]
    rw [inner_smul_right,k x (h e),mul_zero]
  have j : ⟪v,v⟫_ℂ = 0 := by
    change ⟪v,E a - ∫ x, p x • Y x⟫_ℂ = 0
    rw [inner_sub_right,inner_eq_zero_symm.mp (z _ _ m),c,sub_zero]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp j)

theorem regular_points : RegularPointClaim := by
  intro T I n E K b g u W Z r d X k e
  obtain ⟨Y,s,j,y⟩ := point_family (T := T) r d e
  refine ⟨Y,y,j,fun a p m h => ?_⟩
  have i := integrate_point (T := T) k y (mode_weight d m).1 h
  exact ⟨i,vector_smear (T := T) r d s m h i⟩

#print axioms FieldReconstruction.vector_smear
#print axioms FieldReconstruction.regular_points
end FieldReconstruction
