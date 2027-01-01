import ChargeLimit.Plaquettes.Upper

/-! Use even base points and omit one terminal slice. At least half of all coarse sites are available. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Plaquettes

open Step17Prep.Finite
open Force (action energy chord faces loop)
open Bulk (count mean scale Estimates)
open Minor (fermionic)
variable {N : ℕ+} {i j k : Fin 4} {β r s t u d A B C : ℝ} {c : SU2 → ℝ}
  {U : GaugeField (N*2)} {x : Paper.Lattice N} {y : Paper.Lattice (N*2)} {L : Ordered.Regulators}
open Haar (Edge)
open Bulk (dir rank vertices pivots square changeAt hit miss pivot)
variable {e f : Edge (N*2)}

def rows (N : ℕ+) := Finset.univ.filter fun x : Paper.Lattice N => (x 0).val + 1 < N.val

lemma row : x ∈ rows N ↔ (x 0).val + 1 < N.val := by simp [rows]

lemma even (x : Paper.Lattice N) (i : Fin 4) :
    (fineDisplacement x i).val = 2 * (x i).val := by
  have hl := ZMod.val_lt (x i)
  rw [fineDisplacement,ZMod.val_natCast,Nat.mod_eq_of_lt]
  rw [PNat.mul_coe]
  norm_num
  omega

lemma alternate (hn : 2 ≤ N.val) (x : Paper.Lattice N) :
    x ∈ rows N ∨ x + unitStep 0 ∈ rows N := by
  simp only [row]
  by_cases h : (x 0).val + 1 < N.val
  · exact Or.inl h
  have he : (x 0).val + 1 = N.val := by have := ZMod.val_lt (x 0); omega
  right
  rw [Pi.add_apply,unitStep,Pi.single_eq_same,ZMod.val_add,
    ZMod.val_one'' (show N.val ≠ 1 by omega),he,Nat.mod_self]
  omega

lemma rows_card (hn : 2 ≤ N.val) : count N ≤ 2 * (rows N).card := by
  let g := Equiv.addRight (unitStep (N:=N) 0)
  have h : Finset.univ ⊆ rows N ∪ (rows N).image g.symm := by
    intro x _
    rcases alternate hn x with he|he
    · exact Finset.mem_union_left _ he
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨g x,he,g.symm_apply_apply x⟩)
  have ht := (Finset.card_le_card h).trans (Finset.card_union_le _ _)
  rwa [Finset.card_image_of_injective _ g.symm.injective,← two_mul,Finset.card_univ,
    TreeHaar.card_sites,← count] at ht

end ChargeLimit.Plaquettes
