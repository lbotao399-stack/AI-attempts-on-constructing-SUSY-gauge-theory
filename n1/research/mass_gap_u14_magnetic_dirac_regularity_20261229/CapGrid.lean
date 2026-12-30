import Regularity.CapBox

/-!
# A polynomial fine-grid threshold uniform over the locations of both tests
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

def resolvedLower (s : Selection) (n : ℕ) [NeZero n] (B : ℝ)
    (h k : C(UnitBox,ℝ)) (R : ℝ) : Prop :=
  ∀ K, ready s B n K → ∀ A ∈ patch (reference s.ε n) ((n:ℝ)⁻¹^4),
    ∀ d : Band A B, ∀ u v, PairedRead d.F u v →
      ∃ v₀ : ℝ, R < v₀ ∧ modeRead h k u v = v₀

theorem resolved_floor (e : commonLower h k R) (g : referenceStart s ≤ n)
    (i : 7*readRate s B < n) {r : ℝ} (p : resolves n h r) (q : resolves n k r)
    (a₀ : ‖h‖ ≤ 1) (b₀ : ‖k‖ ≤ 1)
    (t : pairError r 1 (14*(readRate s B*(n:ℝ)⁻¹)) < R) :
    resolvedLower s n B h k R := by
  obtain ⟨w,l,f⟩ := (e.2 s).1
  obtain ⟨x,y,m⟩ := lines_exist s
  intro K a A j d u v z
  have error := (arbitrary_error m a j z g i p q a₀ b₀).trans_lt t
  obtain ⟨v₀,vv⟩ := read_real h k u v
  rw [vv,f x y m,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_lt] at error
  exact ⟨v₀,by linarith only [l,error.1],vv⟩

def capBound (c : ℝ) (M : ℕ) :=
  ∀ a ∈ box, ∀ b ∈ box, ∀ δ : ℝ, 0 < δ → δ < 1/2 →
    commonLower (capBox a δ) (capBox b δ) (c*δ^M)

theorem cap_resolution {M : ℕ} (k : 0 < c) (t : capBound c M) :
      ∀ s : Selection, ∀ B : ℝ, ∃ P : ℝ, 0 < P ∧
      ∀ n : ℕ, ∀ [NeZero n], referenceStart s ≤ n →
      ∀ δ : ℝ, 0 < δ → δ < 1/2 → P < (n:ℝ)*δ^(M+2) →
      ∀ a ∈ box, ∀ b ∈ box, resolvedLower s n B (capBox a δ) (capBox b δ) (c*δ^M) := by
  obtain ⟨D,d,w⟩ := capBox_resolves
  intro s B
  refine ⟨_,resolution_pos k d (readRate s B),?_⟩
  intro n _ g δ p h u a ha b hb
  have v : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have l : δ ≤ 1 := by linarith
  exact resolved_floor (t a ha b hb δ p h) g (resolution_pre p l d v k u).1
    (w n a δ p) (w n b δ p) (capBox_small _ _) (capBox_small _ _)
    (resolution_error p l d v k u)

#print axioms XuGap.MagneticGrid.Regularity.resolvedLower
#print axioms XuGap.MagneticGrid.Regularity.resolved_floor
#print axioms XuGap.MagneticGrid.Regularity.capBound
#print axioms XuGap.MagneticGrid.Regularity.cap_resolution

end XuGap.MagneticGrid.Regularity
