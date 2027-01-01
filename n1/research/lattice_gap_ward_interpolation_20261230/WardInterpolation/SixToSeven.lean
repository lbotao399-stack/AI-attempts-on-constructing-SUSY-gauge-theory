import WardInterpolation.Readout
import WardInterpolation.Finite

/-! The first nontrivial input weight. The input is a spin pair, the output
is given in the original six-dimensional space and 24 explicit coefficients. -/

noncomputable section
namespace WardWeights
open LatticeGap MassLift WardInterpolation
open scoped BigOperators
set_option maxHeartbeats 850000

variable {I : Type*} (A : Observations Label I) (J : Current Label I)

theorem at_most_31 : budget A (Label.dim 7) ≤ 31 := by
  have h := budget_le A (Label.dim 7)
  rw [thirty] at h
  exact h

/-- Only six inputs. Each block can contain unrelated selections and
spectators. The approximant can vary from block to block. -/
def SixTests : Prop :=
  ∀ p : SpinPair, ∀ S : Finset I, S.card ≤ 31 →
    TestOn A J (Label.dim 7) (pairLabel p).val S

/-- A single coefficient matrix for all probes, at every precision. -/
theorem six_criterion :
    SixTests A J ↔ ∃ d : Third →ₗ[ℂ] Coeffs,
      ∀ V : Third, observe A (assemble (d V)) = correct A J V.val := by
  constructor
  · intro h
    let b := (correct A J).comp (Label.dim 6).subtype
    have all : pairSpan ≤ ((Label.dim 7).map (observe A)).comap b := by
      apply Submodule.span_le.mpr
      rintro _ ⟨p, rfl⟩
      exact (finite_iff A J (D := Label.dim 7) (pairLabel p).val).mp
        (fun S hs => h p S (hs.trans (at_most_31 A)))
    obtain ⟨j, hj⟩ := filtered_section Label.dim labelDim_mono (observe A)
    have fit (V : Third) : observe A (j (b V)) = b V ∧ j (b V) ∈ Label.dim 7 :=
      hj 7 _ (all (show V ∈ pairSpan by rw [spin_span]; trivial))
    let f := (j.comp b).codRestrict (Label.dim 7) (fun V => (fit V).2)
    refine ⟨coordinates.symm.toLinearMap.comp f, fun V => ?_⟩
    have e : assemble (coordinates.symm (f V)) = j (b V) :=
      congrArg Subtype.val (coordinates.apply_symm_apply (f V))
    change observe A (assemble (coordinates.symm (f V))) = b V
    rw [e, (fit V).1]
  · rintro ⟨d, hd⟩ p S _
    exact test_of_exact A J (assemble_mem (d (pairLabel p))) (fun i _ =>
      congrFun (hd (pairLabel p)) i)

/-- On failure there is a specific spin pair and a fixed ε>0 for which
one block defeats all 30 coefficients and every vacuum scalar. -/
theorem six_obstruction (bad : ¬ ∃ d : Third →ₗ[ℂ] Coeffs,
    ∀ V : Third, observe A (assemble (d V)) = correct A J V.val) :
    ∃ p : SpinPair, ∃ S : Finset I, S.card ≤ 31 ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ z : Coeffs, ∃ i ∈ S, ∀ c : ℂ, ∃ᶠ t in tailFilter,
        ¬ (‖J.anchor i (pairLabel p).val t - c‖ < ε ∧
          ‖J.flux i (pairLabel p).val t - (A.insert i (assemble z) t + c * A.word i t)‖ < ε) := by
  have h := mt (six_criterion A J).mp bad
  unfold SixTests TestOn at h
  push_neg at h
  obtain ⟨p, S, hs, ε, he, no⟩ := h
  refine ⟨p, S, hs, ε, he, fun z => ?_⟩
  obtain ⟨i, hi, reject⟩ := no (assemble z) (assemble_mem z)
  exact ⟨i, hi, fun c => Filter.not_eventually.mp (reject c)⟩

end WardWeights
end
