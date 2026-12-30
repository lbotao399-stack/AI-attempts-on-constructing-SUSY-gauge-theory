import SelectedSector.CommonExterior
import SelectedSector.Site

/-! A single reading on the Euclidean time axis suffices. The
empty-spectator Ward identity moves it into a nonzero equal-time
spatial chart. The vacuum limit there then follows from purity
and the already registered square. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 2400000

open NativeOriginalFreeSpectator947
variable {W I : Type} [AddCommGroup W] [Module ℂ W]
    {Q bar : Fin 2 → Module.End ℂ W} {s : W} {J : Current Q bar s}
    {P : Module.End ℂ W} {T : SiteData I W}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {L : Type} [Group L] [TopologicalSpace L]
    {Z : ContinuumSector S L (Bool × W)} (N : Laws J Z.fields)
variable [MeasurableSpace L] {B : SpinKinematics Z.action} {M : Motion Z}
    (O : Orbit J M B)
variable (u : CommonSite J P T) (hp : M.a M.z = P)

def CommonSite.empty (ξ : ℂ) (u : CommonSite J P T) : Prop :=
  ∃ i, (∀ j, u.move true j i = 0) ∧
    atUnit T (J.π false J.one) i (J.π false J.one) = 1 ∧
    T.obs i (diagonal (side ((family T).radius (generator i)))) s s = ξ

theorem CommonSite.vacant {ξ : ℂ} (h : u.empty ξ) (sq : point Z.fields (false,s)^2 = ξ)
    (v : Spatial) (hv : ‖v‖ = 1) : Vacant (u.exterior N O hp) := by
  obtain ⟨i,hi,hu,he⟩ := h
  let A := pullSite (N.equiv Z) T
  let r := (family A).radius (generator i)
  have hr : 0 < r := (family A).pos _
  have h₁ : r/2 < r := half_lt_self hr
  refine ⟨i,hi,?_,v,r,hr,hv,h₁,?_⟩
  · rw [pullSite.unit,N.unit_read]
    exact hu
  let x := spaceVector ((-r/2) • v)
  have hx : ‖x‖ = r/2 := by
    unfold x
    rw [spaceVector_norm,norm_smul,hv,mul_one,Real.norm_eq_abs,
      neg_div,abs_neg,abs_of_pos (half_pos hr)]
  have hx' : -x = spaceVector ((r/2) • v) := by
    unfold x
    rw [neg_div,neg_smul,map_neg,neg_neg]
  have h₀ : A.obs i (diagonal x) (N.phi Z) (N.phi Z) = ξ := by
    let a := u.exterior N O hp
    have k := (a.vacant i hi).constant (O.scalarField N) (a.separated (N.identity Z)).position
      (norm_pos_iff.mp ((half_pos hr).trans_eq hx.symm)) (hx.trans_lt h₁)
      (side_ne hr) ((side_norm hr).trans_lt h₁)
    rw [family_apply _ _ _ (diagonal_small (norm_pos_iff.mp
      ((half_pos hr).trans_eq hx.symm)) (hx.trans_lt h₁)),
      family_apply _ _ _ (diagonal_small (side_ne hr) ((side_norm hr).trans_lt h₁))] at k
    refine k.trans ?_
    rw [pullSite.obs,N.phi_read]
    exact he
  have h₂ : A.obs i (x,spaceVector ((r/2) • v)) (N.phi Z) (N.phi Z) = ξ := by
    rw [←hx']
    exact h₀
  apply tendsto_const_nhds.congr'
  filter_upwards with k
  rw [vacuum_ordered Z (N.tags.chiral s J.chiral) _ _ (probe_mass _ _) (probe_mass _ _),sq]
  exact h₂

#print axioms XuGap.SelectedSector.CommonSite.empty
#print axioms XuGap.SelectedSector.CommonSite.vacant
end XuGap.SelectedSector
