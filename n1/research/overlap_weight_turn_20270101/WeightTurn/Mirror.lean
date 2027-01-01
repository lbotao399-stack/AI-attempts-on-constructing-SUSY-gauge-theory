import WeightTurn.Glue

/-! Reflection of the same switched map, with the sign of each test derivative. No condition is imposed on a column before its release. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix ContDiff
open LatticeGap LatticeDag LatticeDag.Symmetry
open LatticeCharacter Recon.Quarter
namespace WeightTurn

open LatticeDag.OneMap OrderedIndex

variable {tr : Trajectory} {J : Columns} {s : Region} {B : Label →ₗ[ℂ] Raw}
  {R : Renormalization tr}

def mirrorActive (s : Region) (J : Columns) : Prop :=
  ∀ d V, PureWeight d V → ∀ i N, s d i N → ∀ μ γ,
    J d (lrefl μ V) i N γ = Symmetry.sign μ γ • Symmetry.refl μ (J d V i N γ)

theorem mirror_pure :
    Covariant R ↔ ∀ d V, PureWeight d V → ∀ μ, fam R (lrefl μ V) = frefl μ (fam R V) := by
  refine ⟨fun c _ V _ μ => c.refl μ V,fun h => ?_⟩
  rw [reflect_iff]
  intro i N μ V γ
  obtain ⟨n,v⟩ := exists_dim V
  have f : fam R (lrefl μ V) = frefl μ (fam R V) := by
    rw [← parts v,map_sum,map_sum,map_sum,map_sum]
    exact Finset.sum_congr rfl fun d _ => h _ _ (homogeneous_part d V) μ
  exact congrArg (fun F : Fam => F i N γ) f

theorem glued_mirror (b : Lift B) (e : fam R = combine (switched s J B)) :
    Covariant R ↔ mirrorActive s J := by
  constructor
  · intro a d V v i N p μ γ
    rw [← realized e d V v i N p,← realized e d _ (v.reflect μ) i N p]
    exact of_covariant a i N μ V γ
  intro a
  rw [mirror_pure]
  intro d V v μ
  funext i N
  ext1 γ
  rw [frefl_apply,built_at e v,built_at e (v.reflect μ)]
  split
  · next p => exact a d V v i N p μ γ
  · exact of_covariant (bare_covariant tr b) i N μ V γ

theorem one_map (p : Priced tr s J) (m : mirrorActive s J) (a : turnActive s J) :
    ∃ R : Renormalization tr, Covariant R ∧ Aligned R ∧ realizes R s J ∧
      ∃ B, Lift B ∧ fam R = combine (switched s J B) := by
  obtain ⟨B,b⟩ := exists_lift
  obtain ⟨R,e,_⟩ := build p b
  exact ⟨R,(glued_mirror b e).mpr m,(glued_turn b e).mpr a,realized e,B,b,e⟩

end WeightTurn

#print axioms WeightTurn.mirror_pure
#print axioms WeightTurn.glued_mirror
#print axioms WeightTurn.one_map
