import SelectedSector.FaithfulSpin
import XuGap.DottedOddBound

/-! Evenness of the entire exceptional tensor follows from the
central sign on the quartic orbit. Both statistics assertions use
the same sign on the same faithful space. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 2000000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H}
variable {W L : Type} [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L]
variable {Q bar : Fin 2 → Module.End ℂ W} {s : W} {J : Current Q bar s}
    {Z : ContinuumSector S L (Bool × W)}
variable [MeasurableSpace L] {B : SpinKinematics Z.action} {M : Motion Z}
variable (N : Laws J Z.fields) (O : Orbit J M B)

theorem Orbit.even_R (X : SpinSlots 1 5) : M.a M.z (O.R X) = O.R X := by
  let D := (M.a M.z).comp O.R - O.R
  have h : Submodule.span ℂ (extremal 1 5 '' univ) ≤ LinearMap.ker D := by
    apply Submodule.span_le.mpr
    rintro _ ⟨z,_,rfl⟩
    rw [←dottedQuartic_line]
    apply LinearMap.mem_ker.mpr
    change M.a M.z (O.R _) - O.R _ = 0
    have e (x : WeylPair) : dottedQuartic (-x) = dottedQuartic x := by
      rw [←neg_one_smul ℂ x,dottedQuartic_scale]
      norm_num
    rw [O.quartic,O.spin,LinearMap.neg_apply,Module.End.one_apply,e,sub_self]
  rw [extremal_span 1 5 isOpen_univ univ_nonempty] at h
  exact sub_eq_zero.mp (show D X = 0 from h Submodule.mem_top)

def Orbit.lift : SpinSlots 1 5 →ₗ[ℂ] N.Space Z :=
  (N.equiv Z).symm.toLinearMap.comp O.R

theorem Orbit.lift_read (X : SpinSlots 1 5) : N.equiv Z (O.lift N X) = O.R X :=
  (N.equiv Z).apply_symm_apply _

def Orbit.multiplet : SpinMultiplet (N.chart Z) B (O.lift N) where
  act := M.act N
  point := M.point N
  axial := O.current_act N
  left := O.left_act N
  right := O.right_act N
  base := by
    apply (N.equiv Z).injective
    rw [O.lift_read,O.base,N.B_read]
  quartic g u := by
    apply (N.equiv Z).injective
    rw [M.pushed,O.lift_read,O.lift_read,O.quartic]
  current_even := (O.parity N).axial
  tensor_even X := by
    apply (O.parity N).even
    change M.act N M.z (O.lift N X) = _
    apply (N.equiv Z).injective
    rw [M.pushed,O.lift_read,O.even_R]

theorem Orbit.finite : (O.multiplet N).tensorFields := by
  intro v
  obtain ⟨n,w,a,h⟩ := O.tensor (N.equiv Z v)
  refine ⟨n,w,fun i => (N.equiv Z).symm (a i),fun g => ?_⟩
  change M.act N g v = _
  apply (N.equiv Z).injective
  simp only [M.pushed,h,map_sum,map_smul,LinearEquiv.apply_symm_apply]

theorem Orbit.sign : (O.multiplet N).act B.central = (O.parity N).sign :=
  (O.multiplet N).factors (O.finite N) (h:=M.z) (B.central_matrix.trans O.spin.symm)

theorem Orbit.even : (O.multiplet N).statistics := by
  intro v h
  rw [O.sign] at h
  exact (O.parity N).even h

theorem Orbit.odd : (O.multiplet N).oddStatistics := by
  intro v h
  rw [O.sign] at h
  apply N.parity
  intro f
  have e := (O.parity N).test f false v
  rw [h,map_neg,if_neg (by decide : ¬false = true)] at e
  change (N.fields Z).smear f false v = 0
  exact (smul_eq_zero.mp (show (2:ℂ) • (N.fields Z).smear f false v = 0 by
    rw [two_smul,←sub_neg_eq_add,e,sub_self])).resolve_left two_ne_zero

theorem Orbit.invariant (g : L) : (O.multiplet N).act g (N.phi Z) = N.phi Z :=
  M.scalar N O.fixed g

#print axioms XuGap.SelectedSector.Orbit.even_R
#print axioms XuGap.SelectedSector.Orbit.lift
#print axioms XuGap.SelectedSector.Orbit.lift_read
#print axioms XuGap.SelectedSector.Orbit.multiplet
#print axioms XuGap.SelectedSector.Orbit.finite
#print axioms XuGap.SelectedSector.Orbit.sign
#print axioms XuGap.SelectedSector.Orbit.even
#print axioms XuGap.SelectedSector.Orbit.odd
#print axioms XuGap.SelectedSector.Orbit.invariant
end XuGap.SelectedSector
