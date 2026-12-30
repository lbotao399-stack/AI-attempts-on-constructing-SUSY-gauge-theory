import TargetReconstruction.Reconstruction.Nodes
import Recon.Compose.Kernels

namespace TargetReconstruction.Donor
open MeasureTheory Filter Complex Paper GoT LatticeGap
open scoped Topology InnerProductSpace
noncomputable section

variable {k : ℕ}

/-- The inequalities for all pairs in the paper imply the donor inequalities for neighbours. -/
private theorem tube_map {z : Fin k → Fin 4 → ℂ} (hz : z ∈ Paper.tube k) :
    (fun j => toOldC (z j)) ∈ LatticeGap.tube k := by
  intro i j ij
  obtain ⟨ht, hs⟩ := hz i j (Fin.lt_def.mpr (by omega))
  simp [lorentzForm, metric, Fin.sum_univ_four] at hs
  simp [toOldC, Fin.sum_univ_three]
  constructor
  · simp only [sub_im] at ht
    linarith
  · linarith

/-- Reordering the complex coordinates and negating the spatial ones is holomorphic. -/
private theorem tube_diff :
    Differentiable ℂ (fun (z : Fin k → Fin 4 → ℂ) j => toOldC (z j)) := by
  refine differentiable_pi.mpr fun j => differentiable_pi.mpr fun μ => ?_
  fin_cases μ <;> simp [toOldC] <;> fun_prop

/-- The pointwise coordinate change preserves product volume. -/
private theorem tube_volume :
    MeasurePreserving (fun (x : Fin k → Space) j => toOld (x j)) :=
  volume_preserving_pi (α' := fun _ : Fin k => Space) (β' := fun _ => E4)
    (f := fun _ => toOld) fun _ => toOld.measurePreserving

/-- The pointwise coordinate change is a measurable embedding. -/
private theorem tube_embedding :
    MeasurableEmbedding (fun (x : Fin k → Space) j => toOld (x j)) := by
  let e : (Fin k → Space) ≃ᵐ (Fin k → E4) :=
    MeasurableEquiv.piCongrRight (fun _ => toOld.toHomeomorph.toMeasurableEquiv)
  exact e.measurableEmbedding

/-- A common imaginary time translation relates the two approaches to the boundary. -/
private theorem tube_shifted (hs : TubeShift) {T : GoT.Theory} (hT : Fields T)
    (sp : T.U.SpectrumIn GoT.forwardCone) {v : Fin k → T.L} {F}
    (hF : LatticeGap.Continues T v F) {ε : ℝ} (he : 0 < ε) (x : Fin k → Space) :
    F (fun j => toOldC (shifted ε x j)) = F (Recon.bd (fun j => toOld (x j)) ε) := by
  let a : Fin 4 → ℂ := fun μ => if μ = 0 then -((ε * k : ℝ) * I) else 0
  have eq : (fun j => toOldC (shifted ε x j)) =
      fun j => Recon.bd (fun i => toOld (x i)) ε j + a := by
    funext j μ
    fin_cases μ <;> simp [toOldC, shifted, Recon.bd, toOld, a]
    ring
  rw [eq]
  exact hs T hT sp k v F hF _ (Recon.bd_mem _ he) a

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Folding the new fields over a word applies the corresponding product of donor fields. -/
private theorem tube_word (U : PoincareRep H) (Ω : U.smooth)
    (φ : V →ₗ[ℂ] GoT.Test →ₗ[ℂ] Module.End ℂ U.smooth) (W : ∀ n : ℕ, (Fin n → V) → (Fin n → Fin 4 → ℂ) → ℂ)
    (v : Fin k → V) (h : Fin k → TargetReconstruction.Test) :
    (new U Ω φ W).word (List.ofFn fun j => (v j, h j)) Ω =
      (List.ofFn fun j => φ (v j) (pull (h j))).prod Ω := by
  induction k with
  | zero => simp [Theory.word]
  | succ k ih =>
    simp only [List.ofFn_succ, List.prod_cons, Module.End.mul_apply, Theory.word, List.foldr_cons]
    exact congrArg (φ (v 0) (pull (h 0))) (ih (fun j => v j.succ) (fun j => h j.succ))

/-- The continued functions in the new coordinates have the required analyticity and boundary values. -/
theorem tubeCoordinates : TubeCoordinates := by
  intro hs hb V _ _ o H _ _ _ U Ω φ W old
  constructor
  · intro k v
    exact (old.continues k v).1.comp tube_diff.differentiableOn (fun _ hz => tube_map hz)
  intro k v h m
  obtain ⟨hi, hl⟩ := hb _ old.fields old.spectrum k v _ (old.continues k v) (fun j => pull (h j))
  let g (ε : ℝ) (y : Fin k → E4) := W k v (Recon.bd y ε) * ∏ j, pull (h j) (y j)
  have eq (ε : ℝ) (he : 0 < ε) :
      (fun x : Fin k → Space => (∏ j, h j (x j)) * (new U Ω φ W).continued v (shifted ε x)) =
        g ε ∘ (fun x j => toOld (x j)) := by
    funext x
    change (∏ j, h j (x j)) * W k v (fun j => toOldC (shifted ε x j)) = g ε (fun j => toOld (x j))
    rw [tube_shifted hs old.fields old.spectrum (old.continues k v) he, mul_comm]
    have hp (j : Fin k) : pull (h j) (toOld (x j)) = h j (x j) := by
      change h j (toOld.symm (toOld (x j))) = _
      rw [LinearIsometryEquiv.symm_apply_apply]
    simp only [g, hp]
  constructor
  · intro ε he
    rw [eq ε he]
    exact tube_volume.integrable_comp_of_integrable (hi ε he)
  · change Tendsto _ _ (𝓝 ⟪(Ω : H), ((new U Ω φ W).word (List.ofFn fun j => (v j, h j)) Ω).val⟫_ℂ)
    rw [tube_word]
    refine hl.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε he
    rw [eq ε he]
    exact (tube_volume.integral_comp tube_embedding (g ε)).symm

end
end TargetReconstruction.Donor
