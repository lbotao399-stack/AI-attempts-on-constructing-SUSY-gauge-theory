import NullTwist.Bilinear

/-! Use the original non-null plus bilinear and a parity even linear functional on classical labels. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open LatticeGap LatticeDag LatticeDag.Ordered LatticeDag.Compact LatticeDag.BoundsSplit
open XuGap (ActualU1FiniteRegulator)
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open LatticeCharacter MeasureTheory
open LatticeDag.FieldNodes LatticeDag.Xi PairedWords
open LatticeGap.Xi
open OrderedIndex
open LatticeDag.OneMap LatticeDag.Symmetry
namespace NullTwist

abbrev seed : Label := singlet 0 1

theorem seed_turn : lQuarter seed = -seed := by
  have e : rawQuarter (singletRaw 0 1) = -singletRaw 0 1 := by
    simp only [singletRaw, map_sum, rawQuarter_word, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, factorPhase, letterPhase]
    norm_num [spinPhase,Complex.I_mul_I]
  apply Subtype.ext
  rw [lQuarter_mk seed (singletRaw 0 1) rfl,e,map_neg]
  rfl

theorem seed_parity : lpar seed = seed := by
  rw [← LatticeCharacter.square,seed_turn,map_neg,seed_turn,neg_neg]

theorem seed_project : project (-1) seed = (4:ℂ) • seed := by
  simp only [project,seed_turn,map_neg]
  module

theorem functional :
    ∃ b : Label →ₗ[ℂ] ℂ, b seed = 1 ∧ ∀ V, b (lpar V) = b V := by
  obtain ⟨l,ne,_⟩ := Submodule.exists_dual_map_eq_bot_of_nmem singlet_not_freeNull inferInstance
  change l seed ≠ 0 at ne
  refine ⟨(2 * l seed)⁻¹ • (l + l.comp lpar),?_,?_⟩
  · simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.comp_apply, seed_parity,
      smul_eq_mul, ← two_mul]
    exact inv_mul_cancel₀ (mul_ne_zero two_ne_zero ne)
  · intro V
    simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.comp_apply,
      lpar_lpar, add_comm]

end NullTwist

#print axioms NullTwist.seed_turn
#print axioms NullTwist.seed_parity
#print axioms NullTwist.seed_project
#print axioms NullTwist.functional
