import SelectedSector.AtThreshold
import SelectedSector.CentralMass
import SelectedSector.GroundRange

/-! A central component with a single threshold and its exact pure
registries, with every operator conclusion referring to the same
vectors as the projection identity. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 2400000

section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H}
variable {W L : Type} [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L]
variable {Q bar : Fin 2 → Module.End ℂ W} {s : W} {J : Current Q bar s} {U : Raw S W L}
    {Λ : Type} [MeasurableSpace Λ] {H₀ : Type} [NormedAddCommGroup H₀]
    [InnerProductSpace ℂ H₀] [CompleteSpace H₀] {S₀ : JointSpectrum H₀}
    {F : ContinuumFields S₀.resolution (Bool × W)} {C : Common S₀ F Λ}
variable {ξ : ℂ} {d : ℝ}

theorem Realized.new_threshold (h : Realized U C J ξ) (hd : 0 < d) (hz : S.HP d = 0) :
    AtThreshold U C J ξ d := by
  apply h.threshold
  obtain ⟨n,e,_⟩ := h
  exact ⟨hd,hz,(n.sector e).vacuum_range_mass hd hz⟩

theorem AtThreshold.allowed (h : AtThreshold U C J ξ d) :
    jointSupport S.μ ⊆ SelectedSector.allowed d := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hp⟩ := h
  exact fun _ hm => hp.support _ hm

theorem Realized.exists_energy (h : Realized U C J ξ) : ∃ d, 0 < d ∧ S.HP d = 0 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,d,hd⟩ := h
  exact ⟨d,hd.1,hd.2.1⟩

end

section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H}
variable {W L : Type} [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L]
variable {Λ : Type} [MeasurableSpace Λ] {F : ContinuumFields S.resolution (Bool × W)}
    {C : Common S F Λ} {K : Λ → Type}
    [∀ l, NormedAddCommGroup (K l)] [∀ l, InnerProductSpace ℂ (K l)]
    [∀ l, CompleteSpace (K l)] {S₁ : ∀ l, JointSpectrum (K l)}
    {U : ∀ l, Raw (S₁ l) W L}
    {D₀ : Roster C S₁ (fun l => (U l).fields)}
variable {Q bar : Fin 2 → Module.End ℂ W} {s : W} {J : Current Q bar s} {ξ : ℂ}

structure PatchGap (C : Common S F Λ) (U : ∀ l, Raw (S₁ l) W L)
    (J : Current Q bar s) (ξ : ℂ) (A : Set Λ) (d : ℝ) : Prop where
  measurable : MeasurableSet A
  positive : 0 < d
  pure : ∀ l ∈ A, AtThreshold (U l) C J ξ d
  cut : S.cut d * C.p A = S.cut 0 * C.p A
  range_eq : range (fun x => S.cut d (C.p A x)) =
    range (fun c : Lp ℂ 2 C.ν => actualRNScalarGroundMap C.p C.P
      (actualRNScalarRestrict C.p C.P c A measurable))
  support : jointSupport (fun x => S.μ (C.p A x)) ⊆ allowed d

theorem Sample.patch (h : Sample D₀) {A : Set Λ} (hA : MeasurableSet A)
    {δ : ℝ} (hd : 0 < δ) (hr : ∀ l ∈ A, Realized (U l) C J ξ)
    (hz : ∀ l ∈ A, (S₁ l).HP δ = 0) : PatchGap C U J ξ A δ := by
  have hp (l) (hl : l ∈ A) := (hr l hl).new_threshold hd (hz l hl)
  have hm := Eventually.of_forall (f:=ae C.ν) fun l => (U l).translates
  have hv := Eventually.of_forall (f:=ae C.ν) fun l => (U l).ground
  have he := (h.restricted hm hv hd.le _ hA).mpr
    ((ae_restrict_iff' hA).mpr (Eventually.of_forall hz))
  exact ⟨hA,hd,hp,he,C.low_range hA he,(h.central_mass hm hv hA).mpr
    ((ae_restrict_iff' hA).mpr (Eventually.of_forall fun l hl => (hp l hl).allowed))⟩
end

#print axioms XuGap.SelectedSector.Realized.new_threshold
#print axioms XuGap.SelectedSector.AtThreshold.allowed
#print axioms XuGap.SelectedSector.Realized.exists_energy
#print axioms XuGap.SelectedSector.PatchGap
#print axioms XuGap.SelectedSector.Sample.patch
end XuGap.SelectedSector
