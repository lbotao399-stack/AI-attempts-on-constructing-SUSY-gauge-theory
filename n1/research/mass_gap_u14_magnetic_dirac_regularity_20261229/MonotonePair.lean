import Regularity.LowerIntegral

/-!
# Comparison on both original source coordinates with the same vacuum
-/
noncomputable section
namespace XuGap.MagneticGrid.Regularity
open scoped InnerProductSpace BigOperators ContDiff
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 180000
open Filter Topology MeasureTheory
open Matrix
open scoped Matrix.L2OpNorm ComplexConjugate
open XuGap.NativePTransitions947
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.MagneticSpin947 (Spin)
open XuGap.ActualFiniteSU2OverlapU01 (gammaSpin SU2 fundamental colorBasis)
open UnitAddTorus
open XuGap.NativePTransitions947 (Vec Shift)
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.NativeGridCells947 (unitMeasure unitCell unitMeasure_probability)


open XuGap.ActualMagneticGraphBound XuGap.ActualMagneticGraphClosure
variable {s : Selection} {x y : CellSpace}

open XuGap.ActualFiniteSU2OverlapU01 (Config Site linkMeasure)
open XuGap.MagneticFock947
variable {n K : ℕ} [NeZero n] {B R δ c D : ℝ} {a b : Vec} {h k : C(UnitBox,ℝ)}

variable {p : PatchChoice} {A : Config n} {β : ℝ}

variable {S : MagneticScales} {M : ℕ} {ρ Q : ℝ} {u : Micro S} {f g : Vec → ℝ}
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
local instance (r : Micro S) : NeZero r.side := ⟨(micro_side r).ne'⟩

variable {N : ℕ} {P : ℝ}

variable {t d : ℝ} {φ ψ : Vec → ℝ}

theorem localDensity_mono (u : Micro S) {h' k' : C(UnitBox,ℝ)}
    {s : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (a : ∀ x, 0 ≤ h x) (b : ∀ x, 0 ≤ k x)
    (ah : ∀ x, s*h x ≤ h' x) (bk : ∀ x, t*k x ≤ k' x) (A : Config u.side) :
    (s*t)*localDensity u h k A ≤ localDensity u h' k' A := by
  unfold localDensity
  rw [mul_left_comm,Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [←mul_assoc,mul_mul_mul_comm s]
  apply mul_le_mul_of_nonneg_right _ (density_nonneg _ _)
  exact mul_le_mul (ah _) (bk _) (mul_nonneg ht (b _)) ((mul_nonneg hs (a _)).trans (ah _))

theorem certified_mono (e : Even u.side) {s : ℝ} (hs : 0 < s) (ht : 0 < t)
    (cf : Continuous f) (cg : Continuous g) (cφ : Continuous φ) (cψ : Continuous ψ)
    (a : ∀ x ∈ box, 0 ≤ f x) (b : ∀ x ∈ box, 0 ≤ g x)
    (ah : ∀ x ∈ box, s*f x ≤ φ x) (bk : ∀ x ∈ box, t*g x ≤ ψ x)
    (w : certified u f g P) : certified u φ ψ (s*t*P) := by
  obtain ⟨v,_,_,_,p,r,_⟩ := w
  rw [pfVacuum,(pf_integrable u e).2,Complex.ofReal_re] at v
  rw [local_quotient e cf cg,Complex.ofReal_re] at r
  apply certify e cφ cψ v (mul_pos (mul_pos hs ht) p)
  refine (mul_le_mul_of_nonneg_left r (mul_pos hs ht).le).trans ?_
  rw [←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ v.le
  rw [←integral_const_mul]
  refine integral_mono ((localDensity_integrable _ _ _).const_mul _) (localDensity_integrable _ _ _) ?_
  exact localDensity_mono u hs.le ht.le (fun x => a x x.property) (fun x => b x x.property)
    (fun x => ah x x.property) (fun x => bk x x.property)

#print axioms XuGap.MagneticGrid.Regularity.localDensity_mono
#print axioms XuGap.MagneticGrid.Regularity.certified_mono

end XuGap.MagneticGrid.Regularity
