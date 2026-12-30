import SelectedSector.Neutral
import SelectedSector.PositiveSpin

/-! The limiting image and kernel ranks, the forbidden cubic reading
and the scalar shell incidence are conclusions at a common subsequence.
They feed the unchanged neutral-rank theorem. -/
noncomputable section
open Set Filter Topology
open scoped InnerProductSpace
namespace XuGap.SelectedSector
set_option maxHeartbeats 900000

open XuGap.NativeRingNeutralRank947
variable {E F Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [AddCommGroup Y] [Module ℂ Y]
    {b : Y →ₗ[ℂ] E} {q : E →ₗ[ℂ] F} {neutral : Submodule ℂ E}
variable {H V U : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup U] [NormedSpace ℂ U]
variable (D : Neutral b q neutral H V U)

def Neutral.shell : ScalarShell b q neutral := by
  classical
  let e := three_planes D.K D.B D.Z
  let φ := e.choose
  have hφ : StrictMono φ := e.choose_spec.1
  let K := Classical.choice e.choose_spec.2.1
  let B := Classical.choice e.choose_spec.2.2.1
  let Z := Classical.choice e.choose_spec.2.2.2
  refine {
    E0 := H
    T := K.space.map D.coord
    hT := (Submodule.equivMapOfInjective D.coord D.distinct K.space).finrank_eq.symm.trans
      (K.rank (fun n => D.rank (φ n)))
    forbidden := ?_
    L := D.linear
    S2 := D.S₂
    B0 := D.B₀
    Z0 := LinearMap.ker D.charge.toLinearMap
    B_lim := B.space
    Z_lim := Z.space
    linear := D.value
    hits := ?_
    free := D.free
    incl := D.injected hφ B
    bz := ?_
    z := ?_
    square := D.square
    imageRank := B.rank (fun n => (Submodule.equivMapOfInjective (D.T (φ n))
      (D.inj (φ n)) (LinearMap.range (scalarImage b neutral))).finrank_eq.symm)
    kernelRank := Z.rank (fun n => (Submodule.equivMapOfInjective (D.T (φ n))
      (D.inj (φ n)) (LinearMap.ker (q.comp neutral.subtype))).finrank_eq.symm) }
  · rintro _ ⟨v,hv,rfl⟩
    rw [←D.coeff]
    exact K.outgoing (D.c.comp hφ.tendsto_atTop) (D.small.comp hφ.tendsto_atTop)
      (hφ.tendsto_atTop.eventually D.forbidden) v hv
  · rintro _ ⟨v,hv,rfl⟩
    rw [←D.read]
    exact K.incidence B (D.l.comp hφ.tendsto_atTop) (D.small.comp hφ.tendsto_atTop)
      (hφ.tendsto_atTop.eventually D.hit) v hv
  · intro x hx
    exact Z.contains (fun n => D.incl (φ n) (plane_inside _ x)) (B.lift hx)
  intro x hx
  exact Z.outgoing (D.f.comp hφ.tendsto_atTop) (D.small.comp hφ.tendsto_atTop)
    (hφ.tendsto_atTop.eventually D.outgoing) x hx

include D in
theorem Neutral.exact (x : E) (hx : x ∈ neutral) (hc : q x = 0) : ∃ y, b y = x :=
  D.shell.scalar_exact _ hx hc

def Neutral.rotations {G : Type} [Fintype G] (L : LeftAction b q G)
    (act : G → E →ₗ[ℂ] E) (weight : G → ℂ) (total : ∑ g, weight g = 1)
    (averaged : ∀ x, (∑ g, weight g • act g x) ∈ neutral) :
    Rotations b q neutral G := L.rotationsOf D.shell act weight total averaged

#print axioms XuGap.SelectedSector.Neutral.shell
#print axioms XuGap.SelectedSector.Neutral.exact
#print axioms XuGap.SelectedSector.Neutral.rotations
end XuGap.SelectedSector
