import TargetThinRank.Ball
import TargetThinRank.Lattice

/-! Bounded balls in the actual moving planes admit the same two integral tests. -/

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
omit [FiniteDimensional ℂ E] in
theorem plane_control (hp : ∀ m, 0 < p m)
    (pos : 0 ≤ B) (tri : ∀ᶠ k in stages, triangular (C k) (P k) B)
    (err : ∀ i, Tendsto (fun k => C k i - U k i) stages (𝓝 0))
    (src : onRows X c β φ ψ T L U B) (i : I) {M : ℝ} (m₀ : 0 ≤ M) :
    ∀ᶠ u in atTop, ∃ A K d : ℝ, 0 ≤ A ∧ 0 < d ∧ ∀ᶠ v in atTop,
      ∀ x ∈ plane (L (u,v)) (U (u,v)), ‖x‖ ≤ M →
        actual X c β (ψ u) (φ v) (row (T i) x) (T i).spectator A K d := by
  have t := effective L pos tri err
  rw [stages, eventually_curry_iff] at t
  filter_upwards [src i,t] with u r z
  obtain ⟨A,K,d,a₀,d₀,g⟩ := r
  refine ⟨M*A,K,d,mul_nonneg m₀ a₀,d₀,?_⟩
  filter_upwards [g,z] with v f e
  intro x hx b'
  refine on_ball (hp _) a₀ ?_ hx b'
  intro y hy ny
  obtain ⟨α,s,w⟩ := e.2 _ hy
  rw [ny,mul_one] at w
  exact f _ ⟨ny,α,s,w⟩

end
end TargetThinRank

#print axioms TargetThinRank.plane_control
