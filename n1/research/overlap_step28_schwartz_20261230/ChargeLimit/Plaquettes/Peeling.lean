import ChargeLimit.Plaquettes.Select

/-! Each selected loop has the same fresh left multiplier and is unchanged by all earlier pivots. -/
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

lemma room_side (x : Paper.Lattice N) (i : Fin 4) :
    (fineDisplacement x i).val + 1 < (N*2:ℕ+).val := by
  have hx := ZMod.val_lt (x i)
  rw [even,PNat.mul_coe]
  norm_num
  omega

lemma select_move (hi : i ≠ 0) (b : Bool) (he : e ∈ pivots (N*2))
    (g : SU2) (U : GaugeField (N*2)) :
    select b i e (changeAt e g U) = g * select b i e U := by
  by_cases hm : e ∈ marks N i
  · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hm
    rw [at_mark b i hx,at_mark b i hx]
    cases b
    · simpa only [polygon,Bool.false_eq_true,if_false,narrow hx] using
        Bulk.square_pivot he U g
    simp only [polygon,if_true,marked]
    unfold marked at he
    rw [wide_move he hi (room hx) (room_side x i) le_rfl,hit,doubled]
    simp only [side,mul_assoc]
  simp only [select,if_neg hm,Bulk.square_pivot he]

lemma select_fixed (hi : i ≠ 0) (b : Bool) (he : e ∈ pivots (N*2)) (hf : f ∈ pivots (N*2))
    (hne : e ≠ f) (ho : rank e ≤ rank f) (g : SU2) (U : GaugeField (N*2)) :
    select b i f (changeAt e g U) = select b i f U := by
  by_cases hm : f ∈ marks N i
  · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hm
    rw [at_mark b i hx,at_mark b i hx]
    cases b
    · simpa only [polygon,Bool.false_eq_true,if_false,narrow hx] using
        Bulk.square_fixed he hf hne ho U g
    simp only [polygon,if_true]
    unfold marked at hne
    rw [wide_move he hi (room hx) (room_side x i) ho,miss hne.symm]
    rfl
  simp only [select,if_neg hm,Bulk.square_fixed he hf hne ho]

end ChargeLimit.Plaquettes
