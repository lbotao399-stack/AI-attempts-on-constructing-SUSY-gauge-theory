import TargetThinSinglets.Cells

/-! The scalar multiplier is exactly one near any pair diagonal and is supported in a fixed enlargement. -/

namespace TargetThinSinglets
noncomputable section
open Finset Filter MeasureTheory Paper TargetMassCoefficients
open TargetCenteredSusceptibility DoubledMassTarget DoubledMassNativePhase
open DoubledMassNativeJets DoubledMassNativeIntegrability DoubledMassNativeReparam
open TargetBilinearContacts TargetThinOrders TargetThinPolynomials TargetReconstruction
open scoped Matrix.Norms.L2Operator Topology ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ} {Z : Matrix Paper.Field Paper.Field ℂ}
variable {p : ℕ → ℝ} {K : ℕ → ℕ → ℕ+} {β' : ℕ → ℕ → ℝ} {m n : ℕ}
  {F : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ} {X : RawArray p K F}
variable {r : ℕ → Bool → ℂ}
variable {d h : ℝ} {j : ℕ}
open Classical
def collision (d h : ℝ) (x : Fin j → Space) : Prop :=
  ∃ i k, i < k ∧ near d h (x i) (x k)

theorem pieces {hd : 0 < d} {hh : 0 < h} {v : Fin j → Tile hd hh}
    {x : Fin j → Space} (hb : bump v x ≠ 0) (i k : Fin j) :
    coeff hd hh ((v i).val,(v k).val) (x i) (x k) ≠ 0 := by
  have u (l : Fin j) : piece hd hh (v l) (x l) ≠ 0 :=
    fun h => hb (prod_eq_zero (mem_univ l) h)
  exact mul_ne_zero (u i) (u k)

theorem collar_full (hd : 0 < d) (hh : 0 < h) {x : Fin j → Space}
    (e : collision d h x) : collar hd hh x = 1 := by
  obtain ⟨i,k,hi,g⟩ := e
  rw [collar,← bump_unit hd hh x,sum_filter]
  refine sum_congr rfl fun v _ => ?_
  split
  · rfl
  · rename_i hn
    have hz := support_far hd hh (not_not.mp hn i k hi) g
    exact (by_contra fun t => pieces (Ne.symm t) i k hz)

theorem collar_off (hd : 0 < d) (hh : 0 < h) {x : Fin j → Space}
    (e : ¬ collision d (13*h) x) : collar hd hh x = 0 := by
  unfold collar
  refine sum_eq_zero fun v hv => ?_
  by_contra hb
  apply (mem_filter.mp hv).2
  intro i k hi
  have a : ((v i).val,(v k).val) ∈ roster2 hd hh :=
    mem_product.mpr ⟨(v i).property,(v k).property⟩
  exact mem_filter.mpr ⟨a, fun ht => e ⟨i,k,hi,support_close hd hh
    (mem_filter.mpr ⟨a,ht⟩) (pieces hb i k)⟩⟩

end
end TargetThinSinglets

#print axioms TargetThinSinglets.collision
#print axioms TargetThinSinglets.pieces
#print axioms TargetThinSinglets.collar_full
#print axioms TargetThinSinglets.collar_off
