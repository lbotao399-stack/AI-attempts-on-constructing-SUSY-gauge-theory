import TargetReconstruction.Periodic.Nodes

/-!
# The composition: the nodes give `RightAnglesFromPeriods`
-/

namespace TargetReconstruction.Periodic
open Matrix Complex MeasureTheory Filter Paper TargetReconstruction
open scoped Topology ContDiff SchwartzMap ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V} {d : ℕ → ℝ} {S : ℕ → Word V → ℂ}

omit [AddCommGroup V] [Module ℂ V] in
theorem timed {w : Word V} (h : Decreasing w) : Timed w := ⟨h.1, h.2.imp fun h => .inl h⟩

theorem CellBound.limit {ℓ : ℝ} (h : CellBound ℓ S) (L : PointLimit o G S) : CellBoundLimit ℓ G := by
  obtain ⟨C, h⟩ := h
  exact ⟨C, fun κ c w hw hc => le_of_tendsto (L.limit w (timed hw)).norm (h κ c w hc)⟩

theorem shift_back (t : ℝ) (f f' : Test) (h : ∀ x : Space, f' (x - t • EuclideanSpace.single 3 1) = f x) : f' = shift (-t • e₃) f := by
  ext x; rw [shift_apply, ← h]; congr 1; simp [e₃]

omit [AddCommGroup V] [Module ℂ V] in
theorem eq_back {t : ℝ} {w w' : Word V} (h : Earlier t w w') : w' = back t w := by
  induction h with
  | nil => rfl
  | cons h _ ih => exact List.cons_eq_cons.2 ⟨Prod.ext h.1 (shift_back t _ _ h.2), ih⟩

/-- **The nodes give the theorem.** -/
theorem compose (h₁ : CellNode) (h₂ : WordNode) (h₃ : ValueNode) (h₄ : SplitNode) (h₅ : ChainNode) (h₆ : BoundedNode) (h₇ : EnergyNode) (h₈ : PointNode) :
    RightAnglesFromPeriods := by
  intro V _ _ o G d S P L
  obtain ⟨ℓ, hℓ, hc⟩ := P.cells
  have W := h₃ V o G d S P L
  have B := (h₂ h₁ V o d S P ℓ hℓ hc).limit L
  have T := h₆ h₄ V o G ℓ hℓ W B
  have Q := h₈ V o G d S P L W
  exact
    { empty := Q.empty
      smooth := L.smooth
      even := Q.even
      odd := Q.odd
      translation := Q.translation
      rotation := Q.rotation
      positive := fun n c w w' a b => by obtain ⟨r, h, e⟩ := W.positive n c w w' a b; rw [e]; exact h
      real := W.real
      bounded := fun w w' wt a b h => by
        obtain ⟨C, hC⟩ := T w w a a w' b
        exact ⟨C, fun t ht => by rw [eq_back (h t ht)]; exact hC t ht⟩
      null_star := Q.null_star
      null_rot := L.null_rot
      star_star := Q.star_star
      star_rot := L.star_rot
      bound := h₇ h₄ V o G ℓ hℓ W (h₅ h₄ V o G ℓ hℓ W B) T }

end
end TargetReconstruction.Periodic
