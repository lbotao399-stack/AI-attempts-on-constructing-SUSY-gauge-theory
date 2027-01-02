import SelectedSector.ProductGraph
import SelectedSector.ChargeGraph

/-! Closed chiral charges map their entire domains into their
kernels. The closures of all same-chirality anticommutators are
the everywhere-defined zero operator. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : JointSpectrum H} {G : Module.End ℂ S.resolution.smooth}
    {r : EnergyCut G S.cut} {A B : CoreField S.resolution.smooth}

theorem CutPreserving.nil (h : CutPreserving r A) (hn : A.act * A.act = 0)
    {x y : H} (hx : (A.closure S.resolution.dense).Rel x y) :
    (A.closure S.resolution.dense).Rel y 0 := by
  apply (h.maximal _ _).mpr
  intro e he
  rw [←(h.maximal x y).mp hx he,←Module.End.mul_apply,hn,LinearMap.zero_apply,map_zero]

theorem CutPreserving.anti (h : CutPreserving r A) (k : CutPreserving r B)
    (hn : A.act * B.act + B.act * A.act = 0) (x z : H) :
    graphPair x z ∈ closure {w : GraphSpace H | bracketGraph A B w.fst w.snd} ↔ z = 0 := by
  rw [h.bracketGraph_iff k]
  constructor
  · intro h₀
    apply tendsto_nhds_unique (S.cut_tendsto z)
    apply tendsto_const_nhds.congr'
    apply Eventually.of_forall
    intro n
    have he := h₀ (Nat.cast_nonneg n)
    rw [hn,LinearMap.zero_apply] at he
    exact congrArg Subtype.val he
  rintro rfl e he
  rw [hn,LinearMap.zero_apply,map_zero]

section
variable {H₀₀ : Type} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
    {S₀ : JointSpectrum H₀} [CompleteSpace H₀] {ι L : Type} [Group L] [TopologicalSpace L]
    (Z : ContinuumSector S₀ L ι)

theorem keeps_Q (u : WeylPair) : CutPreserving Z.energy (chiral Z u) :=
  fun ⦃_⦄ he => chiral_cut Z u he

theorem keeps_bar (u : WeylPair) : CutPreserving Z.energy (chiral Z u).reverse :=
  fun ⦃_⦄ he => antichiral_cut Z u he

theorem keeps_real (u : WeylPair) : CutPreserving Z.energy (hermitian Z u) :=
  fun ⦃_⦄ he => real_charge_cut Z he u

theorem closed_nil (u : WeylPair) (x y : H₀) :
    (((chiral Z u).closure S₀.resolution.dense).Rel x y →
      ((chiral Z u).closure S₀.resolution.dense).Rel y 0) ∧
    (((chiral Z u).reverse.closure S₀.resolution.dense).Rel x y →
      ((chiral Z u).reverse.closure S₀.resolution.dense).Rel y 0) :=
  ⟨(keeps_Q Z u).nil (homogeneous_zero _ Z.fields.susy.qq _),
   (keeps_bar Z u).nil (homogeneous_zero _ Z.fields.susy.bb _)⟩
end

#print axioms XuGap.SelectedSector.CutPreserving.nil
#print axioms XuGap.SelectedSector.CutPreserving.anti
#print axioms XuGap.SelectedSector.keeps_Q
#print axioms XuGap.SelectedSector.keeps_bar
#print axioms XuGap.SelectedSector.keeps_real
#print axioms XuGap.SelectedSector.closed_nil
end XuGap.SelectedSector
