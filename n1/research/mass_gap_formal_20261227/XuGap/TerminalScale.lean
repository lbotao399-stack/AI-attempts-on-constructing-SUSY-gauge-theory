import XuGap.ReadScale
import XuGap.FarEndpoint

/-!
# Locality at a moving outer radius

Only the polynomial estimate and actual local approximation are used
at the terminal energy. No boost covariance assumption is needed here.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H ι L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
  (X : ContinuumSector S L ι)

variable {X} {r R : ℝ} {p q : Bool} {D F : GapScale → ℝ → H →L[ℂ] H}
  (d : UniformSlice X r p D)


variable {χ : CompactTransfer} {v : Momentum} {W : ℝ → ℝ → H →L[ℂ] H} {s : ℝ}

theorem UniformSlice.terminal (a : UniformSlice X r true D) (j : ℝ) :
    ∃ K, ∀ e : GapScale, Nonempty (OddBoost 1 j K (sliceTranslate S e (D e) 1)) := by
  obtain ⟨m,C,h⟩ := a
  refine ⟨columnOdd C m (r+columnBump.rOut),fun e => ?_⟩
  obtain ⟨z⟩ := h e
  exact z.approx.terminal z.growth le_rfl j

theorem UniformSlice.far (a : UniformSlice X r true D) (p : TransferPatch χ v R)
    (h : ∀ e : GapScale, D e 1 = (↑(((e:ℝ)⁻¹)^((9:ℝ)/2)) : ℂ) • W (e:ℝ)⁻¹ e) :
    ShellEstimate S.interior (X.fields.vacuum : H) s (7/2) (3/2)
      (fun c δ => X.shell.bandRead χ.test c δ (W c⁻¹ c)) := by
  obtain ⟨K,hk⟩ := a.terminal (3/2)
  apply far_shell_estimate (F := fun c => sliceTranslate S (scaleOf c) (D (scaleOf c)) 1)
    p (fun E _ => (S.interior_band E).contraction)
    (fun E _ _ => Classical.choice (hk (scaleOf E)))
  intro E he hu δ _ _
  rw [X.slice_terminal,h,map_smul,scaleOf_val he hu,Real.exp_log (inv_pos.mpr he)]

#print axioms XuGap.UniformSlice.terminal
#print axioms XuGap.UniformSlice.far

end XuGap
