import XuGap.ParityApprox
import XuGap.ChartOdd
import XuGap.ScaledField

/-!
# Uniform local approximations in all physical energy units

The polynomial constant and degree are chosen once for all units.
The index beyond which an approximation satisfies the bound can
depend on the unit system.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H ι L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
  (X : ContinuumSector S L ι)


def UniformSlice (r : ℝ) (p : Bool) (D : GapScale → ℝ → H →L[ℂ] H) : Prop :=
  ∃ m K, ∀ e : GapScale, Nonempty (RegularSlice X e r p (D e) m K)

def magnify (Δ : ℝ) (D : ℝ → H →L[ℂ] H) (e : GapScale) (b : ℝ) :=
  (↑(((e:ℝ)⁻¹)^Δ) : ℂ) • D (b*e)

variable {X} {r R : ℝ} {p q : Bool} {D F : GapScale → ℝ → H →L[ℂ] H}

omit [CompleteSpace H] in
theorem FieldGrowth.magnify_poly {Y : ℝ → H →L[ℂ] H} {m n : ℕ} {Δ K : ℝ}
    (g : FieldGrowth Y Δ K m) (h : Δ ≤ n) (e : GapScale) :
    SliceGrowth (magnify Δ Y e) (n+m) (K*2^(n+m)) := by
  have he := e.property.1
  have ht : 1 ≤ (e:ℝ)⁻¹ := one_le_inv₀ he |>.mpr e.property.2
  have hk := g.constant
  refine ⟨by positivity,fun j => ?_⟩
  have ha := g.scaled h ht (by positivity : 0 < 1+(j:ℝ))
  rw [div_inv_eq_mul] at ha
  rw [mul_assoc,← mul_pow]
  exact ha.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (by linarith) _) hk)

theorem UniformSlice.promote (d : UniformSlice X r p D) (f : UniformSlice X r q F) :
    ∃ m K, 0 ≤ K ∧ ∀ e,
      Nonempty (RegularSlice X e r p (D e) m K) ∧
      Nonempty (RegularSlice X e r q (F e) m K) := by
  obtain ⟨m,K,h⟩ := d
  obtain ⟨n,M,g⟩ := f
  obtain ⟨a⟩ := h physicalUnit
  refine ⟨max m n,max K M,a.growth.nonneg.trans (le_max_left _ _),fun e => ?_⟩
  obtain ⟨b⟩ := h e
  obtain ⟨c⟩ := g e
  exact ⟨⟨b.promote (le_max_left _ _) (le_max_left _ _)⟩,
    ⟨c.promote (le_max_right _ _) (le_max_right _ _)⟩⟩

theorem UniformSlice.product (d : UniformSlice X r p D) (f : UniformSlice X r q F)
    {b : ContDiffBump (0:ℝ)} {x y : Spatial}
    (hs : 6*(r+b.rOut) < ‖y-x‖) (hx : r+‖x‖ ≤ R) (hy : r+‖y‖ ≤ R) :
    UniformSlice X R (p ^^ q) (fun e => S.atPair e x y (D e) (F e)) := by
  obtain ⟨m,K,hk,h⟩ := d.promote f
  obtain ⟨n,M,a⟩ := pairCost_exists S m b hk
  refine ⟨n,M,fun e => ?_⟩
  obtain ⟨⟨w⟩,⟨z⟩⟩ := h e
  exact ⟨w.product a z hs hx hy⟩

#print axioms XuGap.FieldGrowth.magnify_poly
#print axioms XuGap.UniformSlice.promote
#print axioms XuGap.UniformSlice.product

end XuGap
