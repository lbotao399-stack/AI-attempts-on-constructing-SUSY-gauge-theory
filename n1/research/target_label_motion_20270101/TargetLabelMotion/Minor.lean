import TargetLabelMotion.TwoLimits
import TargetLabelMotion.Basis

/-! A minor of ordinary unsummed word values, on the very same two selections. -/

namespace TargetLabelMotion
open Matrix Complex TargetReconstruction Paper
open scoped ComplexConjugate
noncomputable section
open Filter
open scoped Topology SchwartzMap

variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {X : RawArray p N Z} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}
variable {φ ψ : ℕ → ℕ} {S : ℕ → Word X.R → ℂ} {W : Word X.R → ℂ}

def matrix (X : RawArray p N Z) (q : Index → Slot X.R) (F : Word X.R → ℂ) :
    Matrix Index Index ℂ := Matrix.of fun k l => F ((q k).fill (X.b (unit l)))

def witness (X : RawArray p N Z) (c : SU2 → ℝ) (β : ℕ → ℕ → ℝ) (φ ψ : ℕ → ℕ)
    (q : Index → Slot X.R) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ᶠ i in atTop, ∃ᶠ n in atTop,
    ε ≤ ‖(matrix X q (X.value c β (ψ i) (φ n))).det‖

theorem minor_limit (hp : Tendsto (fun i => p (ψ i)) atTop atTop)
    (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W)
    (q : Index → Slot X.R) :
    Tendsto (fun t : ℕ × ℕ => (matrix X q (X.value c β (ψ t.1) (φ t.2))).det)
      stages (𝓝 (matrix X q W).det) := by
  simp only [Matrix.det_apply']
  refine tendsto_finsetSum _ fun σ _ => Tendsto.const_mul _ ?_
  refine tendsto_finsetProd _ fun l _ => ?_
  exact ordered_value hp hS hW ((q (σ l)).disjoint (X.b (unit l)))

theorem exact_witness (hp : Tendsto (fun i => p (ψ i)) atTop atTop)
    (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W)
    (q : Index → Slot X.R) :
    witness X c β φ ψ q ↔ (matrix X q W).det ≠ 0 := by
  have t := (minor_limit hp hS hW q).norm
  constructor
  · rintro ⟨ε,he,hf⟩
    exact norm_pos_iff.mp (he.trans_le (ge_of_tendsto_of_frequently t
      ((frequently_curry_iff _).mpr hf)))
  · intro h
    haveI := stages_neBot
    have a := norm_pos_iff.mpr h
    obtain ⟨ε,he,hε⟩ := exists_between a
    refine ⟨ε,he,?_⟩
    have e := (t.eventually (le_mem_nhds hε)).frequently
    exact (frequently_curry_iff _).mp e

end
end TargetLabelMotion

#print axioms TargetLabelMotion.matrix
#print axioms TargetLabelMotion.witness
#print axioms TargetLabelMotion.minor_limit
#print axioms TargetLabelMotion.exact_witness
