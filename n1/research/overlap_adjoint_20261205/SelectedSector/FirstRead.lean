import SelectedSector.Variations

/-! Four measured first-descendant Gram combinations. The inverse
Pauli formula fixes both the normalization and the sign of the
second physical spatial momentum. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000

open NativeSchwartz
variable {H V : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [AddCommGroup V] [Module ℂ V] {S : JointSpectrum H}
variable (D : Variations S V)

def Variations.p : Fin 4 → Module.End ℂ V :=
  pauliInverse (originalRawMixedOp851 D.q D.bar)

def Variations.moment (w : V) : Fin 4 → ℂ :=
  pauliInverse (fun i j =>
    ⟪D.read (D.bar i w),D.read (D.bar j w)⟫_ℂ + ⟪D.read (D.q j w),D.read (D.q i w)⟫_ℂ)

theorem Variations.mixed (i j : Fin 2) (w : V) :
    D.read (D.q i (D.bar j w) + D.bar j (D.q i w)) =
      (2:ℂ) • D.read (originalRawWordBispinor851 D.p i j w) := by
  have hh := congrArg (fun A : Module.End ℂ V => D.read (A w))
    (pauliInverse_exact (originalRawMixedOp851 D.q D.bar) i j)
  simp only [LinearMap.smul_apply,map_smul] at hh
  exact hh

theorem Variations.moment_pair (j : Fin 4) (w : V) :
    D.moment w j = ⟪D.read w,D.read (D.p j w)⟫_ℂ := by
  rw [Variations.p,pauliInverse_pair]
  have h (i k : Fin 2) : ⟪D.read w,D.read (originalRawMixedOp851 D.q D.bar i k w)⟫_ℂ =
      ⟪D.read (D.bar i w),D.read (D.bar k w)⟫_ℂ +
      ⟪D.read (D.q k w),D.read (D.q i w)⟫_ℂ := by
    rw [D.reverse,D.adjoint,←inner_add_right,←map_add]
    rfl
  simp only [Variations.moment,h]

def Directions : Prop := ∀ j w, HasDerivAt
    (fun t : ℝ => ⟪(D.read w:H),S.U (t • coordinateAxis j) (D.read w)⟫_ℂ)
    (Complex.I * (if j = 0 then D.moment w j else -D.moment w j)) 0

def TimeWard : Prop := ∀ i w, HasDerivAt (fun t : ℝ =>
    ⟪(D.read w:H),S.U (t • coordinateAxis 0) (D.read (D.q i w))⟫_ℂ -
    ⟪(D.read (D.bar i w):H),S.U (t • coordinateAxis 0) (D.read w)⟫_ℂ) 0 0

#print axioms XuGap.SelectedSector.Variations.p
#print axioms XuGap.SelectedSector.Variations.moment
#print axioms XuGap.SelectedSector.Variations.mixed
#print axioms XuGap.SelectedSector.Variations.moment_pair
#print axioms XuGap.SelectedSector.Directions
#print axioms XuGap.SelectedSector.TimeWard
end XuGap.SelectedSector
