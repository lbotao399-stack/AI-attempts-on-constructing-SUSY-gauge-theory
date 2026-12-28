import XuGap.PolynomialRows
import XuGap.PolynomialTurn

/-!
# Extract tensor covariance of each coefficient from the ordinary angular sum
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

attribute [local instance] sphere_compact

attribute [local instance] angularHilbert_finite
variable {d m : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]

variable {T : PolynomialRows V d m} {S : Momentum ≃ₗᵢ[ℝ] Momentum}
    {D : Module.End ℂ V} {K : Module.End ℂ (SlotSpace m)}

theorem PolynomialRows.respects.row (h : T.respects S D K)
    (j : Fin T.n) (ω : UnitSphere₃) (i k : Fin m) :
    D (T.table.op j (sphereInput d ω) (slotUnit i) (slotUnit k)) =
      T.table.op j (sphereInput d (sphereTurn S ω)) (K (slotUnit i)) (K (slotUnit k)) := by
  refine T.independent.separate (v := fun r =>
    D (T.table.op r (sphereInput d ω) (slotUnit i) (slotUnit k)))
    (w := fun r => T.table.op r (sphereInput d (sphereTurn S ω)) (K (slotUnit i))
      (K (slotUnit k))) ?_ j
  filter_upwards [h ω i k] with t ht
  simp only [T.series_eq,map_sum,map_smul] at ht
  exact ht

theorem sphereInput_turn (S : Momentum ≃ₗᵢ[ℝ] Momentum) (ω : UnitSphere₃) :
    modeLift ((cartesianTable d).pull (wickMatrix S)) (sphereInput d ω) =
      sphereInput d (sphereTurn S ω) := by
  rw [sphereInput,modeLift_apply]
  exact Prod.ext rfl ((cartesianTable d).turn_move S ω)

def PolynomialRows.atPair (T : PolynomialRows V d m) (j : Fin T.n) (x y : SlotSpace m) :
    ModeInput d →ₗ[ℂ] V := ((T.table.op j).flip x).flip y

theorem PolynomialRows.respects.mode (h : T.respects S D K) (j : Fin T.n)
    (p : ModeInput d) (i k : Fin m) :
    D (T.table.op j p (slotUnit i) (slotUnit k)) =
      T.table.op j (modeLift ((cartesianTable d).pull (wickMatrix S)) p)
        (K (slotUnit i)) (K (slotUnit k)) := by
  let L := D.comp (T.atPair j (slotUnit i) (slotUnit k))
  let M := (T.atPair j (K (slotUnit i)) (K (slotUnit k))).comp
    (modeLift ((cartesianTable d).pull (wickMatrix S)))
  suffices L = M from LinearMap.congr_fun this p
  apply sphereInput_ext
  intro ω
  rw [show M (sphereInput d ω) =
    T.atPair j (K (slotUnit i)) (K (slotUnit k))
      (modeLift ((cartesianTable d).pull (wickMatrix S)) (sphereInput d ω)) from rfl,
    sphereInput_turn]
  exact h.row j ω i k

#print axioms XuGap.PolynomialRows.respects.row
#print axioms XuGap.sphereInput_turn
#print axioms XuGap.PolynomialRows.respects.mode

end XuGap
