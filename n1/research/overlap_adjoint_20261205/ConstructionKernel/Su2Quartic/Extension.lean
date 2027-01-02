import Su2Quartic.FiberChords

/-! Continuous extension of each complex coefficient to arbitrary hybrid points by the real infimum formula. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Quartic
open XuGap.Su2Construction.Schur
open XuGap.Su2Construction.Joint
open XuGap.Su2Construction.Block
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualU1WilsonFrameU01 ActualU1AdmittedPolarityU01
open ActualU1BlockShiftU01 ActualU1PolaritySpectralU01
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

open XuGap.Su2Construction.Weighted XuGap.Su2Construction.Fine
open CliffordAlgebra
open XuGap.Su2Construction.Scalar
variable {n l : ℕ}


variable {X : Type} {p : X → Prop} {D : X → X → ℝ}

/-- Infimum extension on the set of physically allowed inputs. No admissible
path, extremum selection or smallness assumption on the interpolants. -/
theorem real_extension [Nonempty (Subtype p)]
    (hz : ∀ x, D x x = 0) (hs : ∀ x y, D x y = D y x)
    (ht : ∀ x y z, D x z ≤ D x y + D y z)
    (F : X → ℝ) (h : ∀ x y, p x → p y → F x - F y ≤ D x y) :
    ∃ G : X → ℝ, (∀ x, p x → G x = F x) ∧ ∀ x y, |G x - G y| ≤ D x y := by
  let B (x : X) (z : Subtype p) := F z.val + D x z.val
  let G (x : X) := ⨅ z, B x z
  have hb (x : X) : BddBelow (Set.range (B x)) := by
    obtain ⟨u⟩ := ‹Nonempty (Subtype p)›
    refine ⟨F u.val - D u.val x,?_⟩
    rintro _ ⟨z,rfl⟩
    unfold B
    linarith [h _ _ u.property z.property,ht u.val x z.val]
  have hl (x y : X) : G x ≤ G y + D x y := by
    refine le_ciInf_add (g:=B y) fun z => ?_
    apply (ciInf_le (hb x) z).trans
    unfold B
    linarith [ht x y z.val]
  refine ⟨G,?_,fun x y => abs_le.mpr ⟨?_,?_⟩⟩
  · intro x hx
    apply le_antisymm
    · simpa [B,hz] using ciInf_le (hb x) (⟨x,hx⟩ : Subtype p)
    exact le_ciInf (f:=B x) fun z => by
      unfold B
      linarith [h _ _ hx z.property]
  · rw [hs x y]
    linarith [hl y x]
  linarith [hl x y]

theorem complex_extension [TopologicalSpace X] [Nonempty (Subtype p)]
    (hz : ∀ x, D x x = 0) (hs : ∀ x y, D x y = D y x)
    (ht : ∀ x y z, D x z ≤ D x y + D y z)
    (hc : ∀ y, Continuous (fun x => D x y))
    (F : X → ℂ) (h : ∀ x y, p x → p y → ‖F x - F y‖ ≤ D x y) :
    ∃ G : X → ℂ, Continuous G ∧ (∀ x, p x → G x = F x) ∧
      ∀ x y, ‖G x - G y‖ ≤ 2 * D x y := by
  obtain ⟨R,he,hr⟩ := real_extension (p:=p) hz hs ht (fun x => (F x).re) (by
    intro x y hx hy
    exact (le_abs_self _).trans ((Complex.abs_re_le_norm (F x - F y)).trans (h x y hx hy)))
  obtain ⟨I,hi,hj⟩ := real_extension (p:=p) hz hs ht (fun x => (F x).im) (by
    intro x y hx hy
    exact (le_abs_self _).trans ((Complex.abs_im_le_norm (F x - F y)).trans (h x y hx hy)))
  let G : X → ℂ := fun x => ⟨R x,I x⟩
  have hh (x y : X) : ‖G x - G y‖ ≤ 2 * D x y := by
    rw [two_mul]
    exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add (hr x y) (hj x y))
  refine ⟨G,continuous_iff_continuousAt.mpr ?_,fun x hx => Complex.ext (he x hx) (hi x hx),hh⟩
  intro x
  have hh' : Tendsto (fun y => 2 * D y x) (𝓝 x) (𝓝 0) := by
    simpa only [hz,mul_zero] using (((continuous_const (y:=(2:ℝ))).mul (hc x)).tendsto x)
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun _ => norm_nonneg _) (fun y => hh y x) hh')

end XuGap.Su2Construction.Quartic
end
