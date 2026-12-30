import FdRegLocal
import FdRegMode
import FdRegContinuity
import ToVTFamily
import ToVIGram

/-!
# Point vectors from a single regular reflected pair, with no real-time input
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

theorem pair_limit (r : ∀ i j, ⟪E i,E j⟫_ℂ = K i j) (d : RegularPair K b g u W Z)
    {x y : Fin n → E4} {f l : ℕ → Fin n → Test}
    (ofn : ∀ m, Ordinary W (f m)) (ol : ∀ m, Ordinary W (l m))
    (af : Localized W x (fun m => tensor (f m))) (al : Localized W y (fun m => tensor (l m))) :
    Tendsto (fun ij : ℕ × ℕ => ⟪E (u (f ij.1)),E (u (l ij.2))⟫_ℂ)
      atTop (𝓝 (Z (x,y))) := by
  refine (local_pair d.compact d.pair af al).congr fun ij => ?_
  rw [r,d.value _ _ _ _ (box_mode (ofn ij.1)) (box_mode (ol ij.2)),box_means]

def Sampled (E : I → T.H) (W : Set (Fin n → E4)) (u : (Fin n → Test) → I)
    (x : Fin n → E4) (v : T.H) : Prop :=
  ∃ f : ℕ → Fin n → Test, (∀ j, Ordinary W (f j)) ∧
    Localized W x (fun j => tensor (f j)) ∧ Tendsto (fun j => E (u (f j))) atTop (𝓝 v)

theorem sampled_vector (r : ∀ i j, ⟪E i,E j⟫_ℂ = K i j) (d : RegularPair K b g u W Z)
    {x : Fin n → E4} (hx : x ∈ interior W) : ∃ v : T.H, Sampled (T := T) E W u x v := by
  obtain ⟨f,-,-,c⟩ := family (D := {x}) (C := W) isCompact_singleton
    (singleton_subset_iff.mpr hx)
  obtain ⟨o,l⟩ := c x (mem_singleton _)
  obtain ⟨v,t⟩ := norm_limit (fun j => E (u fun i => f x i j)) (Z (x,x))
    (pair_limit (T := T) r d o o l l)
  exact ⟨v,fun j i => f x i j,o,l,t⟩

theorem sampled_gram (r : ∀ i j, ⟪E i,E j⟫_ℂ = K i j) (d : RegularPair K b g u W Z)
    {x y : Fin n → E4} {v w : T.H} (hx : Sampled (T := T) E W u x v)
    (hy : Sampled (T := T) E W u y w) : ⟪v,w⟫_ℂ = Z (x,y) := by
  obtain ⟨f,o,l,t⟩ := hx
  obtain ⟨f',o',l',t'⟩ := hy
  have h := pair_limit (T := T) r d o o' l l'
  rw [← prod_atTop_atTop_eq] at h
  exact tendsto_nhds_unique ((t.comp tendsto_fst).inner (t'.comp tendsto_snd)) h

theorem point_family (r : ∀ i j, ⟪E i,E j⟫_ℂ = K i j) (d : RegularPair K b g u W Z)
    (j : X ⊆ interior W) : ∃ Y : (Fin n → E4) → T.H,
    (∀ x ∈ X, Sampled (T := T) E W u x (Y x)) ∧
    (∀ x ∈ X, ∀ y ∈ X, ⟪Y x,Y y⟫_ℂ = Z (x,y)) ∧ ContinuousOn Y X := by
  classical
  have k (x : Fin n → E4) : ∃ v : T.H, x ∈ X → Sampled (T := T) E W u x v := by
    by_cases hx : x ∈ X
    · obtain ⟨v,e⟩ := sampled_vector (T := T) r d (j hx)
      exact ⟨v,fun _ => e⟩
    exact ⟨0,fun h => (hx h).elim⟩
  choose Y p using k
  have e : ∀ x ∈ X, ∀ y ∈ X, ⟪Y x,Y y⟫_ℂ = Z (x,y) :=
    fun x hx y hy => sampled_gram (T := T) r d (p x hx) (p y hy)
  exact ⟨Y,p,e,vector_continuity (T := T) d.pair (j.trans interior_subset) e⟩

#print axioms FieldReconstruction.pair_limit
#print axioms FieldReconstruction.Sampled
#print axioms FieldReconstruction.sampled_vector
#print axioms FieldReconstruction.sampled_gram
#print axioms FieldReconstruction.point_family
end FieldReconstruction
