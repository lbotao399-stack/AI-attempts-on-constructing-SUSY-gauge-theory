import HaAction

/-!
# Bounded-weight colour orbits and their continuous finite-dimensional coordinates
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel SourcedLimits Module
namespace LinearJets

open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualU1AdjointAlgebraU01
open LatticeDag.Symmetry
open XuGap.ActualU1SourceWellDefinedU01

theorem turn_letter_mem (u : SU2) (p : Factor) :
    turn u (FreeAlgebra.ι ℂ p) ∈ rawDim p.1.weight := by
  rw [turn_ι]
  refine Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ ?_
  exact Submodule.subset_span ⟨[(p.1,b)],by simp,by simp [wordWeight],by simp [LatticeGap.word]⟩

theorem turn_word_mem (u : SU2) (l : List Factor) (h : l ≠ []) :
    turn u (LatticeGap.word l) ∈ rawDim (wordWeight l) := by
  induction l with
  | nil => exact (h rfl).elim
  | cons p l ih =>
    by_cases e : l = []
    · simpa [e,word_one,wordWeight] using turn_letter_mem u p
    · rw [word_cons,map_mul]
      exact multiply_raw (turn_letter_mem u p) (ih e)

theorem turn_mem (u : SU2) {n : ℕ} {P : Raw} (h : P ∈ rawDim n) :
    turn u P ∈ rawDim n := by
  unfold rawDim at h
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l,h,g,rfl⟩ := hx
    exact rawDim_mono g (turn_word_mem u l h)
  | zero => rw [map_zero];exact zero_mem _
  | add _ _ _ _ a b => rw [map_add];exact add_mem a b
  | smul _ _ _ a => rw [map_smul];exact Submodule.smul_mem _ _ a

theorem continuous_word (l : List Factor) (f : Module.Dual ℂ Raw) :
    Continuous fun u : SU2 => f (turn u (LatticeGap.word l)) := by
  induction l generalizing f with
  | nil => simp only [word_nil,map_one];exact continuous_const
  | cons p l ih =>
    simp only [word_cons,map_mul,turn_ι,Finset.sum_mul,smul_mul_assoc,map_sum,map_smul,smul_eq_mul]
    refine continuous_finset_sum _ fun b _ => ?_
    exact (Complex.continuous_ofReal.comp (adjColor_continuous p.2 b)).mul
      (ih (f.comp (LinearMap.mulLeft ℂ (FreeAlgebra.ι ℂ (p.1,b)))))

theorem continuous_orbit (P : Raw) (f : Module.Dual ℂ Raw) :
    Continuous fun u : SU2 => f (turn u P) := by
  induction mem_word P using Submodule.span_induction with
  | mem p h => obtain ⟨l,rfl⟩ := h;exact continuous_word l f
  | zero => simp only [map_zero];exact continuous_const
  | add _ _ _ _ a b => simp only [map_add];exact a.add b
  | smul _ _ _ a => simp only [map_smul,smul_eq_mul];exact continuous_const.mul a

#print axioms LinearJets.turn_letter_mem
#print axioms LinearJets.turn_word_mem
#print axioms LinearJets.turn_mem
#print axioms LinearJets.continuous_word
#print axioms LinearJets.continuous_orbit
end LinearJets
