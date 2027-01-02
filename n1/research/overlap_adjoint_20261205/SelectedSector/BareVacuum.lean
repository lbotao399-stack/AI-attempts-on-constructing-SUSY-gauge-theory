import SelectedSector.Exterior
import SelectedSector.PointWilson

/-! The empty spectator has zero graded variation. Require the
identity normalization and a single Wick boundary sample, allowing
the vacant spectator to be a designated generator. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}
    [MeasurableSpace Λ] {B : SpinKinematics Z.action} {R : PointLorentz C B}
    {P : PointParity R}
attribute [local instance] sphere_compact
variable {I : Type} {p : Separated I V} {L : SiteData I V}
open NativeOriginalFreeSpectator947
variable {u : V}

variable (e : Exterior P L u)
abbrev generator (i : I) : ProbeIndex I := Finsupp.single i 1

theorem Exterior.eval (i : I) : e.tests.eval (generator i) = atUnit L u i := by
  simp [Exterior.tests,freeProbeEval,generator]

theorem narrower (L : SiteData I V) (i : I) :
    (family L).radius (generator i) ≤ L.radius i :=
  probeRadius_le L.radius _ _ (by simp [generator])

theorem family_apply (L : SiteData I V) (i : I) (x : SitePair)
    (h : separatedAt ((family L).radius (generator i)) x) :
    (family L).obs (generator i) x = L.obs i x := by
  change freeProbePair L.radius L.obs (generator i) x = _
  rw [freeProbePair_valid _ _ _ _ h]
  simp [generator]

include e in
theorem Exterior.vacant (i : I) (h : ∀ j, e.move true j i = 0) :
    EmptyWard P (family L) (generator i) := by
  intro x hx j v w
  rw [family_apply L i _ hx]
  have z := e.pair true j i x ⟨hx.1.trans_le (narrower L i),hx.2⟩ v w
  rw [h,map_zero] at z
  exact z.symm

theorem Exterior.kills (i : I) (h : ∀ j, e.move true j i = 0) (a : ScalarIdentity F u)
    (j : Fin 2) (v : V) : e.tests.eval (generator i) (F.bar j v) = 0 := by
  rw [e.eval]
  have z := e.single a true j i v
  rw [h,map_zero] at z
  exact z

omit [MeasurableSpace Λ] in
theorem VacuumSite.lift {i : I} {k : ι} {s : V}
    (h : VacuumSite Z k ((family L).radius (generator i)) (fun y => L.obs i y s s)) :
    VacuumSite Z k ((family L).radius (generator i))
      (fun y => (family L).obs (generator i) y s s) := by
  obtain ⟨v,d,hd,hv,ha,ht⟩ := h
  refine ⟨v,d,hd,hv,ha,?_⟩
  have hp : separatedAt ((family L).radius (generator i))
      (spaceVector ((-d/2) • v),spaceVector ((d/2) • v)) := by
    let x := spaceVector ((-d/2) • v)
    have hn : ‖x‖ = d/2 := by
      unfold x
      rw [spaceVector_norm,norm_smul,hv,mul_one,Real.norm_eq_abs,neg_div,abs_neg,
        abs_of_pos (half_pos hd)]
    rw [show spaceVector ((d/2) • v) = -x by unfold x; rw [neg_div,neg_smul,map_neg,neg_neg]]
    exact diagonal_small (norm_pos_iff.mp ((half_pos hd).trans_eq hn.symm)) (hn.trans_lt ha)
  dsimp only
  rw [family_apply L i _ hp]
  exact ht

#print axioms XuGap.SelectedSector.generator
#print axioms XuGap.SelectedSector.Exterior.eval
#print axioms XuGap.SelectedSector.narrower
#print axioms XuGap.SelectedSector.family_apply
#print axioms XuGap.SelectedSector.Exterior.vacant
#print axioms XuGap.SelectedSector.Exterior.kills
#print axioms XuGap.SelectedSector.VacuumSite.lift
end XuGap.SelectedSector
