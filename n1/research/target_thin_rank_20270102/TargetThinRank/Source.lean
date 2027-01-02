import TargetThinRank.Directions

/-! The local field hypotheses are exactly the two original insertions and their readings against the empty and nonempty words. -/

namespace TargetThinRank
noncomputable section
open Matrix Paper TargetReconstruction TargetGenerationWords
open TargetThinQuotient TargetThinVolume Filter Topology
open scoped ComplexConjugate SchwartzMap ContDiff ComplexOrder
open TargetThinNull
variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {X : RawArray p N Z} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}
  {m n : ℕ} {φ ψ : ℕ → ℕ} {S : ℕ → Word X.R → ℂ} {W₀ : Word X.R → ℂ}
variable {E I : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {T : I → Experiment X.R E}
variable {ν : ℕ} {U C : ℕ × ℕ → Fin ν → E} {P : ℕ × ℕ → Fin ν → E →L[ℂ] ℂ}
    {L : ℕ × ℕ → E ≃L[ℂ] E} {B : ℝ}

def actual (X : RawArray p N Z) (c : SU2 → ℝ) (β : ℕ → ℕ → ℝ)
    (m n : ℕ) (D : SumOf X.R) (q : Word X.R) (A K d : ℝ) : Prop :=
  let z := ‖vacuum (N m n) (β m n) c‖
  let y := (N m n : ℝ) / p m
  let I := @latticeIntegral (N m n) (β m n) c
  ∃ (s : ℂ) (R G : Observable (N m n)), Tame R ∧ Tame G ∧
    pack X m n D = R - G - s • (1 : Observable (N m n)) ∧
    I R = 0 ∧ ‖I (R * insertion X m n q)‖ ≤ A * (y^K * Real.exp (-d*y)) * z ∧
    ‖I (G * insertion X m n q)‖ ≤ A * y^(-(1/20 : ℝ)) * z ∧
    ‖I G‖ ≤ A * y^(-(1/20 : ℝ)) * z

theorem on_lattice (hc : IsCutoff c) {D : SumOf X.R} {q : Word X.R} {A K d : ℝ}
    (h : actual X c β m n D q A K d) : estimates X c β m n D q A K d := by
  obtain ⟨s,R,G,r,g,e,t⟩ := h
  exact ⟨s,R,G,from_field hc β q r g e,t⟩

def onRows (X : RawArray p N Z) (c : SU2 → ℝ) (β : ℕ → ℕ → ℝ)
    (φ ψ : ℕ → ℕ) (T : I → Experiment X.R E) (L : ℕ × ℕ → E ≃L[ℂ] E)
    (U : ℕ × ℕ → Fin ν → E) (B : ℝ) : Prop :=
  ∀ i, ∀ᶠ u in atTop, ∃ A K d : ℝ, 0 ≤ A ∧ 0 < d ∧ ∀ᶠ v in atTop, ∀ x,
    boundedRow (L (u,v)) (U (u,v)) B x →
      actual X c β (ψ u) (φ v) (row (T i) x) (T i).spectator A K d

end
end TargetThinRank

#print axioms TargetThinRank.actual
#print axioms TargetThinRank.on_lattice
#print axioms TargetThinRank.onRows
