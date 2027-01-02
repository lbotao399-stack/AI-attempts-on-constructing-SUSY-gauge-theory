import TargetThinGluino.RowSlot

/-! Realize the deletion field of the tower price from equation emissions. Registration and both lower readings remain independent requirements. -/

namespace TargetThinGluino
noncomputable section
open Paper Matrix MeasureTheory TargetReconstruction TargetGenerationWords TargetThinVolume
open scoped Matrix.Norms.L2Operator ComplexOrder SchwartzMap
variable {p : ℕ → ℝ} {K : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
  {X : RawArray p K Z} {m n : ℕ} {c : SU2 → ℝ} {β : ℝ}

open TargetThinRows TargetThinNull TargetThinRank
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {ν r t : ℕ}
theorem priced {β' : ℕ → ℕ → ℝ} (S : Tower E ν)
    (T : Experiment X.R E) (a : Costs)
    (hc : IsCutoff c) (hd : 0 < p m) {δ : ℝ}
    (hr : ∀ e ∈ T.spectator, reaches X r e.1) (hk : 2 * (p m / K m n) * (t + (r:ℝ)) < δ)
    (hm : S.mesh = (K m n : ℝ) / p m) (hw : S.g.w-3 ≤ a.b)
    (hh : S.g.schedule.envelope 0 ≤ a.H) (hC : a.C = 0)
    (F : Emission (S.space (S.last+1)) (K m n)) (e : E → ℂ)
    (reg : Registered (m := m) (n := n) S.chain T F e)
    (ht : ∀ j, Tame (F.emit (S.rows j)))
    (hE : ∀ j, ∃ (f : Test) (A : SiteRead (K m n)),
      F.emit (S.rows j) = smearOne (p m) f A ∧ Apart (p m) δ ((0,f) :: T.spectator) ∧
      sameClass (β' m n) c t A 0)
    (low : ∀ j, let x := S.chain.error (S.last+1) (S.rows j)
                Lower S.g.schedule c (β' m n) F (insertion X m n T.spectator) x a.D a.Q a.r a.H ∧
                Lower S.g.schedule c (β' m n) F 1 x a.D a.Q a.r a.H) :
    S.priced X c β' m n T a := by
  refine ⟨hm, hw, hh, F, e, reg, ?_, low⟩
  rw [hC]
  exact slot_deleted hc hd hr hk _ ht hE _ _ _

end
end TargetThinGluino

#print axioms TargetThinGluino.priced
