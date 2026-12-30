import SelectedSector.Application
import SelectedSector.Phases

/-! One exceptional set, determined before the directional source is
inspected. In particular, the original scalar, stress and pure
registry may be used on the same two signs. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 2200000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H}
variable {W L : Type} [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L]
variable {Λ : Type} [MeasurableSpace Λ] {F : ContinuumFields S.resolution (Bool × W)}
    {C : Common S F Λ} {K : Λ → Type}
    [∀ l, NormedAddCommGroup (K l)] [∀ l, InnerProductSpace ℂ (K l)]
    [∀ l, CompleteSpace (K l)] {S₁ : ∀ l, JointSpectrum (K l)}
    {U : ∀ l, Raw (S₁ l) W L}
    {D₀ : Roster C S₁ (fun l => (U l).fields)}
variable [MeasurableSpace L] [IsTopologicalGroup L] [BorelSpace L]
    [LocallyCompactSpace L] [SecondCountableTopology L]
variable {Q bar : Fin 2 → Module.End ℂ W} {s : W} {J : Current Q bar s}
variable {E V Y G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup Y] [Module ℂ Y] [Fintype G]
    {b : Y →ₗ[ℂ] E} {q : E →ₗ[ℂ] V} {neutral : Submodule ℂ E}
    {A : Rotations b q neutral G}
variable {ξ ξP : ℂ} {P : Periodic A ξ ξP} {R : Extraction}
variable {I : Labels b q bar} {τ : ℕ → ℝ} {D : Catalogue W}
variable {a : OriginalRealCompactTest} {d : Direction A}
variable (B₀ : Tags F Q bar) (h : Sample D₀) (ha : Anchored C s a)
    (u : Collision F s a ξ d I) (w : D₀.stress J D) (hτ : Tendsto τ atTop atTop)

include B₀ h ha u w hτ in
theorem Collision.ready (hn : ξ ≠ 0) :
    ∀ᵐ l ∂C.ν, Source (U l) C J D P R I τ → Realized (U l) C J ξ := by
  filter_upwards [u.selected B₀ h ha,w.selected D B₀] with l he hc
  intro a
  exact a.application hτ he.1 he.2 hn (hc he.1)

include B₀ h ha u w hτ in
theorem Collision.realize (hn : ξ ≠ 0)
    (hs : ∀ᵐ l ∂C.ν, Source (U l) C J D P R I τ) :
    ∀ᵐ l ∂C.ν, Realized (U l) C J ξ :=
  hs.mp (u.ready (P:=P) (R:=R) B₀ h ha w hτ hn)

include B₀ h ha u w hτ in
theorem Collision.both (rev : Reverses F (false,s) a) (hξ : 0 < ξ.re) (hi : ξ.im = 0)
    (hs : ∀ᵐ l ∂C.ν, Source (U l) C J D P R I τ) :
    ∃ l k, l ≠ k ∧ Realized (U l) C J ξ ∧ Realized (U k) C J ξ ∧
      point (U l).fields (false,s) = (Real.sqrt ξ.re : ℂ) ∧
      point (U k).fields (false,s) = -(Real.sqrt ξ.re : ℂ) := by
  have hn : ξ ≠ 0 := fun he => hξ.ne' (by rw [he,Complex.zero_re])
  obtain ⟨r⟩ := split_of_square rev hξ hi (u.square C B₀)
  exact r.both (h.point ha u.mass) (u.realize B₀ h ha w hτ hn hs)

#print axioms XuGap.SelectedSector.Collision.ready
#print axioms XuGap.SelectedSector.Collision.realize
#print axioms XuGap.SelectedSector.Collision.both
end XuGap.SelectedSector
