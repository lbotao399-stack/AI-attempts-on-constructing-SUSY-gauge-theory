import SelectedSector.PullBasis
import SelectedSector.CommonExterior
import XuGap.TensorLaw

/-! A single action on the physical spin basis. For the grade it
suffices to check the central element on the basis vectors. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 2100000

section
variable {L W : Type} [Group L] [AddCommGroup W] [Module ℂ W]

structure CommonSpin (a : L →* Module.End ℂ W) (z : L) (b : L →* Module.End ℂ WeylPair)
    (tb : TensorBasis W) : Prop where
  basis : ∀ i, a z (tb.basis i) = if tb.L.odd i.1 then -tb.basis i else tb.basis i
  turn : ∀ g k u d, a g (tb.inject k (spinPairPower _ _ u d)) =
    tb.inject k (spinPairPower _ _ (b g u) (dottedMap (b g) d))

variable {a : L →* Module.End ℂ W} {z : L} {b : L →* Module.End ℂ WeylPair} {tb : TensorBasis W}

theorem CommonSpin.grade (h : CommonSpin a z b tb) (k : tb.L.copy) (x : tb.space k) :
    a z (tb.inject k x) = if tb.L.odd k then -tb.inject k x else tb.inject k x := by
  have he : (a z).comp (tb.inject k) =
      if tb.L.odd k then -tb.inject k else tb.inject k := by
    apply (Pi.basisFun ℂ (tb.L.places k)).ext
    intro i
    rw [LinearMap.comp_apply,tb.inject_unit,h.basis]
    split <;> simp only [LinearMap.neg_apply,tb.inject_unit]
  split <;> split at he <;> first | contradiction | exact LinearMap.congr_fun he x
end

variable {H W L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L]
    {S : JointSpectrum H} {Z : ContinuumSector S L (Bool × W)}
    {Q bar : Fin 2 → Module.End ℂ W} {s : W} {J : Current Q bar s}
    [MeasurableSpace L] {B : SpinKinematics Z.action} {M : Motion Z}
    (N : Laws J Z.fields) (O : Orbit J M B)
variable {tb : TensorBasis W}

theorem Orbit.law (h : CommonSpin M.a M.z B.matrix tb) :
    TensorLaw (O.parity N) (pullBasis (N.equiv Z) tb) where
  grade k x := by
    apply (N.equiv Z).injective
    rw [O.sign_read N (P:=M.a M.z) rfl,pullBasis.inject,h.grade]
    rw [apply_ite (N.equiv Z),map_neg,pullBasis.inject]
    rfl
  turn g k u d := by
    apply (N.equiv Z).injective
    change N.equiv Z (M.act N g _) = _
    rw [M.pushed,pullBasis.inject,pullBasis.inject]
    exact h.turn g k u d

#print axioms XuGap.SelectedSector.CommonSpin
#print axioms XuGap.SelectedSector.CommonSpin.grade
#print axioms XuGap.SelectedSector.Orbit.law
end XuGap.SelectedSector
