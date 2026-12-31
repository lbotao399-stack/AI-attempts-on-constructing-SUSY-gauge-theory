import ChargeLimit.FreeGramTrace

/-! The literal clover insertion and the sum over all four spin and direction indices of the gamma trace. -/
noncomputable section
open Paper Matrix MeasureTheory Filter
open scoped Matrix.Norms.L2Operator Topology SchwartzMap InnerProductSpace
namespace ChargeLimit.FreeGram
open Cube Tubes
variable {g : Test} {p : Space × Space}
open LatticeWard (pair expect_combo expect_scale readable Observable)
open ChargeLimit.Finite Contact
variable {N : ℕ+} {a β : ℝ} {c : SU2 → ℝ} {Z : Normalizer}
variable {f : Test} {α : Fin 4} {w : ℂ}

def strength (x : Lattice N) (α : Fin 4) (U : GaugeField (N*2)) :=
  contractRow (word (unitSpin α)) (data x U)

lemma restrict_spin {E : Type} [AddCommGroup E] [Module ℂ E] (μ α : Fin 4) (v : Fin 4 → E) :
    ∑ t, gamma μ α t • v t =
      ∑ k, gamma μ α (idx (out α) k) • v (idx (out α) k) := by
  have h (t : Fin 4) : gamma μ α t = gamma μ α t * mask (out α) t := by
    have e := congrArg (fun D : Mat => D α t) (proj_slide (side α) μ)
    simpa only [proj,Matrix.diagonal_mul,Matrix.mul_diagonal,mask,out,if_true,one_mul] using! e
  have hz (t : Fin 4) (ht : side t ≠ out α) : gamma μ α t = 0 := by
    simpa only [mask,if_neg ht,mul_zero] using h t
  rw [Fin.sum_univ_four,Fin.sum_univ_two]
  cases he : out α
  · rw [hz 2 (by rw [he]; decide),hz 3 (by rw [he]; decide),
      zero_smul,zero_smul,add_zero,add_zero]
    rfl
  rw [hz 0 (by rw [he]; decide),hz 1 (by rw [he]; decide),
    zero_smul,zero_smul,zero_add,zero_add]
  rfl

theorem site_trace (x : Lattice N) (U : GaugeField (N*2)) (μ α : Fin 4) :
    ∑ t, gamma μ α t • Clover.current 0 1 x μ t U = strength x α U := by
  rw [restrict_spin μ α (fun t => Clover.current 0 1 x μ t U),strength,← one_trace μ]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← actual,combo_T]

theorem gamma_trace (x : Lattice N) (U : GaugeField (N*2)) (α : Fin 4) :
    (∑ μ, ∑ t, gamma μ α t • Clover.current 0 1 x μ t U) = (4:ℂ) • strength x α U := by
  simp only [site_trace,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
  norm_cast

end ChargeLimit.FreeGram
