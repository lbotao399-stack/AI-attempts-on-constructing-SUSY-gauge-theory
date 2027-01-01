import TargetReconstruction.Rotation.Nodes

/-! Sign changes as volume-preserving substitutions on the faces of the box. -/

namespace TargetReconstruction.Rotation.Tail
open Matrix Complex MeasureTheory Paper
noncomputable section

abbrev Coord := Fin 3 → ℝ
abbrev box (r : ℝ) := Set.Icc (fun _ : Fin 3 => -r) (fun _ => r)
def face (μ : Fin 4) (t : ℝ) (z : Coord) : Space :=
  WithLp.toLp 2 (μ.insertNth t z : Fin 4 → ℝ)

@[simp] lemma normal (μ : Fin 4) (t : ℝ) (z : Coord) : face μ t z μ = t :=
  Fin.insertNth_apply_same (α := fun _ => ℝ) μ t z

@[simp] lemma tangent (μ : Fin 4) (t : ℝ) (z : Coord) (j : Fin 3) :
    face μ t z (μ.succAbove j) = z j :=
  Fin.insertNth_apply_succAbove (α := fun _ => ℝ) μ t z j

lemma face_bound {μ : Fin 4} {r t : ℝ} {z : Coord} (ht : |t| = r)
    (hz : z ∈ box r) (ν : Fin 4) : |face μ t z ν| ≤ r := by
  by_cases h : ν = μ
  · simp [h, ht]
  obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq h
  rw [tangent]
  exact abs_le.mpr ⟨hz.1 j,hz.2 j⟩

lemma face_cont (μ : Fin 4) (t : ℝ) : Continuous (face μ t) := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro ν
  by_cases h : ν = μ
  · subst ν
    simp only [Fin.insertNth_apply_same]
    exact continuous_const
  obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq h
  simp only [Fin.insertNth_apply_succAbove]
  exact continuous_apply j

def turn (s : Fin 4 → ℝ) (p : Space) : Space := WithLp.toLp 2 fun i => s i * p i

def changeFace (s : Fin 4 → ℝ) (μ : Fin 4) (z : Coord) : Coord :=
  fun j => s (μ.succAbove j) * z j

lemma face_turn (s : Fin 4 → ℝ) (μ : Fin 4) (t : ℝ) (z : Coord) :
    turn s (face μ t z) = face μ (s μ * t) (changeFace s μ z) := by
  ext i
  change s i * face μ t z i = face μ _ _ i
  by_cases h : i = μ
  · simp [h]
  obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq h
  simp [changeFace]

lemma face_substitution {s : Fin 4 → ℝ} (hs : ∀ i, s i = 1 ∨ s i = -1)
    (μ : Fin 4) (r : ℝ) (f : Coord → ℂ) :
    (∫ z in box r, f (changeFace s μ z)) = ∫ z in box r, f z := by
  have mp : MeasurePreserving (changeFace s μ) volume volume := by
    refine volume_preserving_pi (α' := fun _ : Fin 3 => ℝ) (β' := fun _ => ℝ)
      (f := fun j x => s (μ.succAbove j) * x) ?_
    intro j
    rcases hs (μ.succAbove j) with e | e
    · simp only [e, one_mul]
      exact MeasurePreserving.id _
    · simpa [e] using (Measure.measurePreserving_neg (volume : Measure ℝ))
  have inv : Function.Involutive (changeFace s μ) := by
    intro z
    funext j
    rcases hs (μ.succAbove j) with e | e <;> simp [changeFace, e]
  have maps : Set.MapsTo (changeFace s μ) (box r) (box r) := by
    intro z hz
    have h (j : Fin 3) : -r ≤ changeFace s μ z j ∧ changeFace s μ z j ≤ r := by
      have a : -r ≤ z j := hz.1 j
      have b : z j ≤ r := hz.2 j
      rcases hs (μ.succAbove j) with e | e <;> simp [changeFace, e] <;> constructor <;> linarith
    exact ⟨fun j => (h j).1, fun j => (h j).2⟩
  have pre : changeFace s μ ⁻¹' box r = box r := by
    ext z
    exact ⟨fun hz => inv z ▸ maps hz, fun hz => maps hz⟩
  have res := mp.restrict_preimage (show MeasurableSet (box r) from measurableSet_Icc)
  rw [pre] at res
  exact res.integral_comp (mp.measurable.measurableEmbedding inv.injective) f

def jump (F : Fin 4 → Space → ℂ) (μ : Fin 4) (r : ℝ) (z : Coord) : ℂ :=
  F μ (face μ r z) - F μ (face μ (-r) z)

lemma flux_eq (F : Fin 4 → Space → ℂ) (r : ℝ) :
    fluxOut F 0 r = ∑ μ, ∫ z in box r, jump F μ r z := by
  simp only [fluxOut, zero_add, jump, face]

lemma jump_turn {s : Fin 4 → ℝ} (hs : ∀ i, s i = 1 ∨ s i = -1)
    (F : Fin 4 → Space → ℂ) (μ : Fin 4) (r : ℝ) (z : Coord) :
    (s μ : ℂ) * F μ (turn s (face μ r z)) - (s μ : ℂ) * F μ (turn s (face μ (-r) z)) =
      jump F μ r (changeFace s μ z) := by
  rw [face_turn, face_turn]
  rcases hs μ with e | e <;> simp [jump, e]
  ring

end
end TargetReconstruction.Rotation.Tail
