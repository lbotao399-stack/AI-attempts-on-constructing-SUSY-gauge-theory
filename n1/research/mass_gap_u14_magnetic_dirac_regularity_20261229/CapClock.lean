import Regularity.CapAccuracy

/-!
# A single depth for moving test locations, shrinking widths and all scale choices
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

theorem fine_clock (p : PatchChoice) : ∃ M₀ : ℕ, 0 < M₀ ∧ ∃ J : ℕ,
    ∀ (S : MagneticScales) (Y : Boxes S) (l j : ℕ), J ≤ j →
      referenceStart p.s ≤ (Y.fixed l j).side ∧
      ∀ M : ℕ, M₀ ≤ M → fineTime p M (Y.fixed l j).side := by
  obtain ⟨M,m,L,g⟩ := common_depth p
  obtain ⟨H,h⟩ := side_delay (referenceStart p.s)
  refine ⟨M,m,max H L,?_⟩
  intro S Y l j a
  let d := periodIndex S.x Y.i + Y.k * Y.N j
  have w : (Y.fixed l j).side = 32*3^Y.i*3^d := by
    change S.n*(3^Y.k)^(Y.N j) = _
    rw [Y.side,←pow_mul,mul_assoc,←pow_add]
  have z : j ≤ d := ((Y.deeper.id_le j).trans
    (Nat.le_mul_of_pos_left _ Y.kpos)).trans (Nat.le_add_left _ _)
  rw [w]
  exact ⟨h _ _ (by omega),fun _ e => fine_later m e (g _ _ (by omega))⟩

theorem moving_response (k : 0 < c) (r : capBound c N) :
    ∀ p : PatchChoice, ∃ P : ℝ, 0 < P ∧ ∃ M₀ J : ℕ, 0 < M₀ ∧
    ∀ (S : MagneticScales) (Y : Boxes S) (l j : ℕ), J ≤ j →
    let u := Y.fixed l j
    ∀ δ : ℝ, 0 < δ → δ < 1/2 → P < (u.side:ℝ)*δ^(N+2) →
    ∀ M : ℕ, M₀ ≤ M → P < (M:ℝ)*δ^N →
    ∀ a ∈ box, ∀ b ∈ box,
      certified u (cap a δ) (cap b δ) (price u p M (c*δ^N)) := by
  obtain ⟨D,d,v⟩ := capBox_resolves
  intro p
  obtain ⟨M₀,q,J,h⟩ := fine_clock p
  refine ⟨_,simultaneousCost_pos k d (intercept p.s) (gradient p.s),M₀,J,q,?_⟩
  intro S Y l j h₀ u δ g e a M b t x hx y hy
  have f := h S Y l j h₀
  have m := q.trans_le b
  exact local_sector (fixed_even Y l j) (cap_smooth x δ).continuous (cap_smooth y δ).continuous
    (fun _ _ => (cap_bounds _ _ _).1) (fun _ _ => (cap_bounds _ _ _).1)
    m (r x hx y hy δ g e) ⟨f.2 M b,turn_cost d k g e m f.1 a t v hx hy⟩

#print axioms XuGap.MagneticGrid.Regularity.fine_clock
#print axioms XuGap.MagneticGrid.Regularity.moving_response

end XuGap.MagneticGrid.Regularity
