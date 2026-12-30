import GaugeLift
import GaugeAverage
import GaugeTags

/-! Direct finite-volume instantiation. Haar stays unnormalized after
multiplication by the original corrected density. Complex-valued bounded
Borel spectators (including one) may be inserted on the support. -/
set_option autoImplicit false
set_option maxRecDepth 6500
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat YM.CF.Fock
open Actual1655 Actual1655.Physical Actual1655.Transport MeasureTheory
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Polynomial
attribute [local instance] opCStarAlgebra
namespace Gauge1655

variable {N : Side}
abbrev supportSet (β : ℝ) (b : Faces N) := tsupport (gaugeDensity β b)
abbrev space (β : ℝ) (b : Faces N) := onSupport (linkHaar N) (supportSet β b)

variable (a β : ℝ) (b : Faces N) (sym : SymmetricFaces b)
    (e : Site N ≃ Fin (N.val^4))

def experiment : Data (space β b) (Slots (N.val^4)) (Tag N) where
  C := blockCharge false _
  D x := flatD e x.val
  probe x := tagged a β b e x.val
  inv := flatInv _
  skew := flatSkew _
  start x := flatStartSkew β b sym e x.val x.property
  entries i j := good_continuousOn _ (isClosed_tsupport _).isCompact
    ((continuous_id.matrix_elem i j).comp_continuousOn (flatContinuous β b sym e))
  probes r i := good_restrict _ _ (taggedGood a β b e r i)

def lower (a : ℝ) : ℂ := (Real.sqrt a : ℂ)
def upper (a : ℝ) : ℂ := (lower a)⁻¹

theorem reciprocal (ha : 0 < a) : upper a * lower a = 1 := by
  exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 ha).ne')

def weighed (L : supportSet β b → ℂ) (x : supportSet β b) : ℂ :=
  (gaugeDensity β b x.val : ℂ) * L x

theorem weighedGood (L : supportSet β b → ℂ) (ok : (space β b).good L) :
    (space β b).good (weighed β b L) :=
  (space β b).mul (good_restrict _ _
    (good_continuous _ (Complex.continuous_ofReal.comp (gaugeDensity_cont β b)))) ok

variable (es os : List (Tag N))

def literal (U : Bkg N) (m : ℂ) : ℂ :=
  Contact1655.physical (flatD e U) (-(blockCharge false (N.val^4))) (upper a) (lower a) m
    (es.map (tagged a β b e U)) (os.map (tagged a β b e U))
    (fun rs => (inserted false (realMass e axes U m) rs).ofLp Finset.univ)

theorem literalValue (x : supportSet β b) (m : ℂ) :
    literal a β b e es os x.val m =
      value (experiment a β b sym e) (upper a) (lower a) es os x m := by
  unfold literal
  simp only [flatInserted β b sym e x.val x.property m]
  rfl

abbrev HaarLaw (L : supportSet β b → ℂ) (P : ℂ[X]) :=
  Law (experiment a β b sym e) (Contact1655.layout (N.val^4))
    (upper a) (lower a) es os (weighed β b L) P

/-- Every coefficient, before any normalization. This also works with
empty support. The physical specialization uses even N, a>0 and β>0. -/
theorem haarLaw (L : supportSet β b → ℂ) (ok : (space β b).good L) :
    ∃ P, HaarLaw a β b sym e es os L P :=
  integrateContact _ _ _ _ _ _ _ (weighedGood β b L ok)

def haarTerm (m : ℂ) (U : Bkg N) :=
  (gaugeDensity β b U : ℂ) * literal a β b e es os U m

/-- Literal Fock insertions integrated on the full link space. Values of
the unweighted expression outside the closed support are irrelevant. -/
theorem originalIntegral :
    ∃ P, HaarLaw a β b sym e es os (fun _ => 1) P ∧
      ∀ m, Integrable (haarTerm a β b e es os m) (linkHaar N) ∧
        P.eval m = ∫ U, haarTerm a β b e es os m U ∂linkHaar N := by
  obtain ⟨P,h⟩ := haarLaw a β b sym e es os _ ((space β b).const 1)
  refine ⟨P,h,fun m => ?_⟩
  have i := h.integral.atMass m
  have z := h.integral.polynomial m
  have r (x : supportSet β b) :
      weighed β b (fun _ => 1) x *
        value (experiment a β b sym e) (upper a) (lower a) es os x m =
        haarTerm a β b e es os m x.val := by
    rw [haarTerm,literalValue a β b sym, weighed,mul_one]
  simp only [r] at i z
  have off (U : Bkg N) (hu : U ∉ supportSet β b) : haarTerm a β b e es os m U = 0 := by
    have hz : gaugeDensity β b U = 0 := by
      by_contra hn
      exact hu (subset_closure (Function.mem_support.mpr hn))
    simp only [haarTerm,hz,Complex.ofReal_zero,zero_mul]
  have hU := support_zero (linkHaar N) (isClosed_tsupport _).measurableSet off i
  exact ⟨hU.1,z.trans hU.2⟩

variable (L : supportSet β b → ℂ) (P : ℂ[X])

theorem originalCoefficient (law : HaarLaw a β b sym e es os L P) (k : ℕ) :
    let f := fun x => weighed β b L x * reduced (experiment a β b sym e)
      (Contact1655.layout (N.val^4)) (upper a) (lower a) es os x k
    Integrable (extendZero f) (linkHaar N) ∧
      P.coeff k = ∫ U, extendZero f U ∂linkHaar N :=
  ambient _ (isClosed_tsupport _).measurableSet (law.mixed k)

theorem originalDerivative (law : HaarLaw a β b sym e es os L P) :
    let f := fun x => weighed β b L x * moving (experiment a β b sym e)
      (Contact1655.layout (N.val^4)) (upper a) (lower a) es os x
    Integrable (extendZero f) (linkHaar N) ∧
      P.coeff 1 = ∫ U, extendZero f U ∂linkHaar N :=
  ambient _ (isClosed_tsupport _).measurableSet law.derivative

theorem originalOdd (ha : 0 < a) (law : HaarLaw a β b sym e es os L P)
    (bal : es.length = os.length)
    (hz : ∀ U ∈ supportSet β b, exponential (realStart e U) Finset.univ = 0) :
    let q := fun x => weighed β b L x * (minorAt (experiment a β b sym e) es os x *
      Majorana1655.saturation (Majorana1655.numerator false (realStart e x.val) (blockCharge false (N.val^4))
        (6*N.val^4) [] (Contact1655.layout (N.val^4)).slots) (Majorana1655.unitAt 1))
    P.eval 0 = 0 ∧ Integrable (extendZero q) (linkHaar N) ∧
      P.coeff 1 = ∫ U, extendZero q U ∂linkHaar N := by
  have size : Fintype.card (Slots (N.val^4)) = 2*(6*N.val^4) := by
    rw [Fintype.card_fin,← Nat.mul_assoc]
  have y := law.odd (reciprocal a ha) bal _ size (fun x _ => by
    change exponential (blockCharge false _ * flatD e x.val) Finset.univ = 0
    rw [flatStart]
    exact hz x.val x.property)
  have t := ambient (linkHaar N) (isClosed_tsupport _).measurableSet y.2
  refine ⟨y.1, ?_⟩
  simpa only [experiment,flatStart] using t

/-- Ambient integrals before any cancellation, with every mass coefficient.
The support-only term is extended by zero after weighting. -/
def HaarPiece (term : supportSet β b → ℂ → ℂ) : Prop :=
  ∃ (p : supportSet β b → ℂ[X]) (Q : ℂ[X]),
    Integrated (space β b) (fun x m => weighed β b L x * term x m) p Q ∧
    (∀ m,
      let f := extendZero (s := supportSet β b) (fun x => weighed β b L x * term x m)
      Integrable f (linkHaar N) ∧ Q.eval m = ∫ U, f U ∂linkHaar N) ∧
    (∀ k,
      let g := extendZero (s := supportSet β b) (fun x => (p x).coeff k)
      Integrable g (linkHaar N) ∧ Q.coeff k = ∫ U, g U ∂linkHaar N)

theorem haarPiece (ok : (space β b).good L) {term : supportSet β b → ℂ → ℂ}
    (h : Series (space β b) term) : HaarPiece β b L term := by
  obtain ⟨p,Q,q⟩ := integrateTerm _ (weighedGood β b L ok) h
  have hs := (isClosed_tsupport (gaugeDensity β b)).measurableSet
  exact ⟨p,Q,q,fun m => ambient _ hs ⟨q.atMass m,q.polynomial m⟩,
    fun k => ambient _ hs ⟨q.allOrders.regular k,q.coefficients k⟩⟩

theorem originalPieces (ok : (space β b).good L) (r t : Tag N) (i : Slots (N.val^4)) :
    let d := experiment a β b sym e
    HaarPiece β b L (fun x _ => ordRow d (lower a) x r i) ∧
    HaarPiece β b L (fun x m => eqRow d (upper a) x m r i) ∧
    HaarPiece β b L (fun x m => contact d (upper a) x m r t) ∧
    HaarPiece β b L (fun x m => raw d (upper a) (lower a) os x m es) := by
  let d := experiment a β b sym e
  exact ⟨haarPiece β b L ok (seriesFixed _ ((space β b).mul
      ((space β b).const (lower a)) (d.probes r i))),
    haarPiece β b L ok (seriesEquation d _ _ _),
    haarPiece β b L ok (seriesContact d _ _ _),
    haarPiece β b L ok (seriesRaw d _ _ _ _)⟩

end Gauge1655
