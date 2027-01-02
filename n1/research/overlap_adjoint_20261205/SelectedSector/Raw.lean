import SelectedSector.Selection
import SelectedSector.Boost
import XuGap.ActualCommonRNU18Registry

/-! Original charge and field registers before selecting any sector.
No invariant vacuum read, dense word images, rank-one cut, pure state,
point scalar or terminal estimate is supplied here. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 900000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H}
variable {W L : Type} [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L]

structure Raw (S : JointSpectrum H) (W L : Type)
    [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L] where
  F : ActualRNContinuumRegister (R:=S.resolution) (Bool × W)
  Q : Fin 2 → ActualRNDiagonalRegister S.resolution
  B : Fin 2 → ActualRNDiagonalRegister S.resolution
  hS : ActualRNChargeBandLaws (actualRNMomentumRegister S) Q B
  T : H →L[ℂ] H
  hInv : ∀ v, T (T v) = v
  hAdj : ContinuousLinearMap.adjoint T = T
  hComm : ∀ k, Commute T (S.resolution.band k)
  Ω : S.resolution.smooth
  hΩ : ‖(Ω:H)‖ = 1
  hEven : T Ω = Ω
  hQ : ∀ i k, (Q i).col k * T = (-1:ℂ) • (T * (Q i).col k)
  hBar : ∀ i k, (B i).col k * T = (-1:ℂ) • (T * (B i).col k)
  hHom : ∀ i f k, (F.forward i f).cols k * T =
    actualRNFieldParityScalar (F.parity i) • (T * (F.forward i f).cols k)
  A : ActualOriginalPoincareFiber (L:=L) S
  a : L →* Module.End ℂ W
  z : L
  hW : ∀ g, A.W g Ω = Ω
  hz : ∀ g, z * g = g * z
  hzP : ∀ x : Momentum, A.P z x = x
  hzCols : ∀ i (f : SpaceTest), HasCompactSupport (⇑f : Momentum → ℂ) → ∀ k,
    (F.forward (i.1,a z i.2) f).cols k =
      actualRNFieldParityScalar (F.parity i) • (F.forward i f).cols k
  hTranslate : ∀ i (f : SpaceTest), HasCompactSupport (⇑f : Momentum → ℂ) → ∀ x k,
    S.U (splitPosition x) * (F.forward i f).cols k =
      (F.forward i (actualTestShift x f)).cols k * S.U (splitPosition x)
  hLor : ∀ g i (f : SpaceTest), HasCompactSupport (⇑f : Momentum → ℂ) → ∀ k (v : H),
    A.action.transform g ((F.forward i f).act
      ⟨S.resolution.band k v,S.resolution.band_smooth k v⟩) =
    (F.forward (i.1,a g i.2) (actualShapePush (A.P g) f)).act
      (A.action.transform g ⟨S.resolution.band k v,S.resolution.band_smooth k v⟩)

variable (D : Raw S W L)

def Raw.fields : ContinuumFields S.resolution (Bool × W) :=
  actualRNSelectedFields D.F D.Q D.B D.hS D.T D.hInv D.hAdj D.hComm D.Ω D.hΩ D.hEven
    D.hQ D.hBar D.hHom

theorem Raw.ground : S.cut 0 D.fields.vacuum = D.fields.vacuum :=
  boost_ground D.A.action D.Ω D.hW

theorem Raw.translates : Translates S D.fields :=
  fun i f hf y v => actualRNFieldRegister_translate (D.F.forward i f)
    (D.F.forward i (actualTestShift y f)) y (D.hTranslate i f hf y) v

def Raw.odd : Prop :=
  ∃ i x j k, D.F.parity i = true ∧
    S.resolution.band j * (D.F.point i).B x j k * S.resolution.band k ≠ 0

theorem Raw.bare (o : D.odd) : ActualPrimaryBareFiber D.fields D.A D.a D.z :=
  actualRNSelectedBare D.F D.Q D.B D.hS D.T D.hInv D.hAdj D.hComm D.Ω D.hΩ D.hEven
    D.hQ D.hBar D.hHom D.A D.a D.z D.ground D.hW D.hz D.hzP D.hzCols D.hTranslate D.hLor o

variable {Λ : Type} [MeasurableSpace Λ]
    {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    {U : JointSpectrum Y} {F : ContinuumFields U.resolution (Bool × W)}
    {C : Common U F Λ}

/-- The exact original U18 receiver on the original ordered compact words. -/
def Raw.registry (e : Eligible C S D.fields) (o : D.odd) : ActualRNU18Registry S W L :=
  ⟨D.F,D.Q,D.B,D.hS,D.T,D.hInv,D.hAdj,D.hComm,D.Ω,D.hΩ,D.hEven,D.hQ,D.hBar,D.hHom,
    D.A,D.a,D.z,D.bare o,fun i => words D.fields (C.r i),e.dense,e.word⟩

theorem Raw.same (e : Eligible C S D.fields) (o : D.odd) :
    (D.registry e o).sector.fields = D.fields := rfl

theorem Raw.point (e : Eligible C S D.fields) (o : D.odd) (i : Bool × W) :
    (D.registry e o).scalar i = (D.fields.form i).read 0 D.Ω D.Ω := rfl

variable {K : Λ → Type} [∀ l, NormedAddCommGroup (K l)] [∀ l, InnerProductSpace ℂ (K l)]
    [∀ l, CompleteSpace (K l)] {T : ∀ l, JointSpectrum (K l)}
    {Ds : ∀ l, Raw (T l) W L}
    {R : Roster C T (fun l => (Ds l).fields)}

theorem Sample.eligible (h : Sample R) :
    ∀ᵐ l ∂C.ν, Eligible C (T l) (Ds l).fields :=
  h.select (Eventually.of_forall fun l => (Ds l).translates)
    (Eventually.of_forall fun l => (Ds l).ground)

#print axioms XuGap.SelectedSector.Raw
#print axioms XuGap.SelectedSector.Raw.fields
#print axioms XuGap.SelectedSector.Raw.ground
#print axioms XuGap.SelectedSector.Raw.translates
#print axioms XuGap.SelectedSector.Raw.odd
#print axioms XuGap.SelectedSector.Raw.bare
#print axioms XuGap.SelectedSector.Raw.registry
#print axioms XuGap.SelectedSector.Raw.same
#print axioms XuGap.SelectedSector.Raw.point
#print axioms XuGap.SelectedSector.Sample.eligible
end XuGap.SelectedSector
