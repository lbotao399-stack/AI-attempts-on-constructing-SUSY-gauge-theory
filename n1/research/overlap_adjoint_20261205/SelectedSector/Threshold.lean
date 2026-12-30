import SelectedSector.Conull
import XuGap.VacuumCut

/-! Lowering the two cutoffs to a single positive value retains
both literal projection identities. There is no uniform bound over
a family of sectors in this argument. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 900000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H}
variable {W L : Type} [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L]
variable {U : Raw S W L} {d d' : ℝ}

theorem Raw.gap.lower (h : U.gap d) (h0 : 0 < d') (hd : d' ≤ d) : U.gap d' := by
  obtain ⟨hp,hz,hc,hm⟩ := h
  have hz' : S.HP d' = 0 := by
    have e := S.cut_HP d' d
    rwa [min_eq_left hd,hz,mul_zero,eq_comm] at e
  have he : S.cut d' = S.cut d := by
    ext x
    rw [S.cut_kernel h0.le x (by rw [hz']; rfl),S.cut_kernel hp.le x (by rw [hz]; rfl)]
  refine ⟨h0,hz',by rw [he,hc],fun p hq => ?_⟩
  exact (hm p hq).imp_right (fun e => (pow_le_pow_left₀ h0.le hd 2).trans e)

variable {Λ : Type} [MeasurableSpace Λ] {K : Λ → Type}
    [∀ l, NormedAddCommGroup (K l)] [∀ l, InnerProductSpace ℂ (K l)]
    [∀ l, CompleteSpace (K l)] {S₁ : ∀ l, JointSpectrum (K l)}
    {R : ∀ l, Raw (S₁ l) W L} {F : ContinuumFields S.resolution (Bool × W)}
    {C : Common S F Λ} {Q bar : Fin 2 → Module.End ℂ W} {s : W} {J : Current Q bar s}
    {ξ : ℂ} {l k : Λ}

theorem Realized.together (hl : Realized (R l) C J ξ) (hk : Realized (R k) C J ξ) :
    ∃ d : ℝ, (R l).gap d ∧ (R k).gap d := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,d,hd⟩ := hl
  obtain ⟨_,_,_,_,_,_,_,_,_,_,e,he⟩ := hk
  have hp := lt_min hd.1 he.1
  exact ⟨min d e,hd.lower hp (min_le_left _ _),he.lower hp (min_le_right _ _)⟩

#print axioms XuGap.SelectedSector.Raw.gap.lower
#print axioms XuGap.SelectedSector.Realized.together
end XuGap.SelectedSector
