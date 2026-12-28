import XuGap.RotatedRows
import XuGap.SlotCovariance
import XuGap.OrbitControl

/-!
# Ordered errors and rotation of the full coefficient sum
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {I V : Type} [AddCommGroup V] [Module ℂ V]
attribute [local instance] sphere_compact
attribute [local instance] angularHilbert_finite

variable {m d : ℕ} (T : PolynomialRows V d m) (R : V →ₗ[ℂ] SlotSpace m)
    (P₀ : Separated I V) (A₀ : SiteData I V)

def PolynomialRows.seriesMap (t : ℝ) (ω : UnitSphere₃) : SlotPairing m V :=
  ∑ j, T.c j t • (T.table.op j (sphereInput d ω))

theorem PolynomialRows.seriesMap_apply (t : ℝ) (ω : UnitSphere₃) (x y : SlotSpace m) :
    T.seriesMap t ω x y = T.series t ω x y := by
  simp only [seriesMap,T.series_eq,LinearMap.sum_apply,LinearMap.smul_apply]

def PolynomialRows.remainder (k : I) (b : Bool) (t : ℝ) (ω : UnitSphere₃) : PairValue V :=
  SiteData.rate b t • (A₀.obs k (relativeSite t ω.val) -
    ((((T.seriesMap t ω).comp R).compl₂ R).compr₂ (P₀.eval k)))

theorem PolynomialRows.remainder_apply (k : I) (b : Bool) (t : ℝ) (ω : UnitSphere₃) (v w : V) :
    T.remainder R P₀ A₀ k b t ω v w = SiteData.rate b t *
      (A₀.obs k (relativeSite t ω.val) v w - P₀.eval k (T.series t ω (R v) (R w))) := by
  rw [← T.seriesMap_apply]
  rfl

variable {T} {S : Momentum ≃ₗᵢ[ℝ] Momentum}
    {D : Module.End ℂ V} {K : Module.End ℂ (SlotSpace m)}

theorem PolynomialRows.respects.series (h : T.respects S D K)
    (t : ℝ) (ω : UnitSphere₃) (x y : SlotSpace m) :
    D (T.series t ω x y) = T.series t (sphereTurn S ω) (K x) (K y) := by
  simp only [PolynomialRows.series_eq,map_sum,map_smul]
  exact Finset.sum_congr rfl fun j _ => congrArg (T.c j t • ·)
    (slotPairs_transform _ _ _ _ (h.row j ω) x y)

#print axioms XuGap.PolynomialRows.seriesMap_apply
#print axioms XuGap.PolynomialRows.remainder_apply
#print axioms XuGap.PolynomialRows.respects.series

end XuGap
