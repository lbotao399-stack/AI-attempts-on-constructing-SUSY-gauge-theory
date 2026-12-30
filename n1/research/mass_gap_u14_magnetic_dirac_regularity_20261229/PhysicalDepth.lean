import Regularity.PhysicalDelay

/-!
# One physical pair fixed before passing to microscopic cutoffs and then periods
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

theorem Physical.uniform_depth (w : Physical f g) (p : PatchChoice) (k : 0 < c)
    (z : capBound c N) :
    ∃ L ρ P : ℝ, 0 < L ∧ 0 < ρ ∧ 0 < P ∧ ∃ M₀ j₀ : ℕ, 0 < M₀ ∧
    ∀ (S : MagneticScales), Charts S.period f g → 4*ρ < S.period →
    ∀ Y : Boxes S, ∀ l j : ℕ, delay N j₀ Y ≤ j →
      localCertificate p f g L c ρ P N M₀ (Y.fixed l j) := by
  obtain ⟨a,b,s,t,ρ,h,g⟩ := w.patches
  obtain ⟨P,q,M₀,J,m,h₀⟩ := moving_response k z p
  obtain ⟨j₀,r⟩ := common_delay h.2.1 P J N
  refine ⟨s*t,ρ,P,mul_pos h.1 g.1,h.2.1,q,M₀,j₀,m,?_⟩
  intro S u y Y l j t
  obtain ⟨x,i⟩ := r S Y l j t
  have v := div_pos h.2.1 u.pos
  have e : ρ/S.period < 1/2 := (div_lt_iff₀ u.pos).mpr (by linarith [h.2.1])
  obtain ⟨a₀,b₀,c₀⟩ := width_bounds N M₀ q v (by linarith)
  have ha := central_embedding (u.fit₁ a (subset_tsupport _ (h.1.trans_le
    (h.2.2 _ (by rw [dist_self];exact h.2.1.le))).ne'))
  have hb := central_embedding (u.fit₂ b (subset_tsupport _ (g.1.trans_le
    (g.2.2 _ (by rw [dist_self];exact g.2.1.le))).ne'))
  exact ⟨a₀,b₀,c₀,physical_insert w u h g y (fixed_even Y l j)
    (h₀ S Y l j x _ v e i _ a₀ b₀ _ ha.closed _ hb.closed)⟩

#print axioms XuGap.MagneticGrid.Regularity.Physical.uniform_depth

end XuGap.MagneticGrid.Regularity
