import GaugeHaar

/-! Six physical contact tests, one spectator and a shared measure. -/
set_option autoImplicit false
set_option maxRecDepth 6500
noncomputable section
open YM YM.Lattice YM.CF YM.CF.Lat
open Actual1655 Actual1655.Physical Actual1655.Transport MeasureTheory
open scoped Matrix Polynomial
namespace Gauge1655

variable {N : Side}
abbrev Profile (N : Side) := Site N → SpinIdx → ℂ
def sampled (e : Site N ≃ Fin (N.val^4)) (f : Profile N) : Spinor (N.val^4) :=
  fun x => f (e.symm x)
def polarLabel (f : Profile N) (p : Fin 6) : Tag N := ⟨true,p,f⟩

variable (a β : ℝ) (b : Faces N) (sym : SymmetricFaces b)
    (e : Site N ≃ Fin (N.val^4)) (f g : Profile N)
def traceConstant : ℂ :=
  3 * (a : ℂ)^4 * ∑ x, bilinear (sampled e f) (sampled e g) x

theorem tracePoint (U : supportSet β b)
    (rank : ∀ x, IsUnit (gram (clover β b x U.val))) :
    ∑ p, minorAt (experiment a β b sym e) [polarLabel f p] [polarLabel g p] U =
      traceConstant a e f g := by
  let P := fun (p : Fin 6) (x : Fin (N.val^4)) (c : Fin 3) =>
    polar (clover β b (e.symm x) U.val) c p
  exact sixPolar a (sampled e f) (sampled e g) P fun x =>
    polarTrace _ (rank (e.symm x)) (cloverReal β b _ U.val)

/-- The AE hypothesis is a finite algebraic zero-set assertion.
See MeasureReview §3 for its paper proof, including period two. -/
theorem traceHaar (ha : 0 < a) (L : supportSet β b → ℂ)
    (P : Fin 6 → ℂ[X]) (Z : ℂ[X])
    (law : ∀ p, HaarLaw a β b sym e [polarLabel f p] [polarLabel g p] L (P p))
    (vac : HaarLaw a β b sym e [] [] L Z)
    (rank : ∀ᵐ U ∂(linkHaar N).comap (Subtype.val : supportSet β b → Bkg N),
      ∀ x, IsUnit (gram (clover β b x U.val))) :
    ∑ p, P p = Polynomial.C (traceConstant a e f g) * Z := by
  exact integratedSpectator (experiment a β b sym e) (Contact1655.layout _) _ _
    (reciprocal a ha) (weighed β b L) (polarLabel f) (polarLabel g)
    (traceConstant a e f g) P Z law vac (rank.mono (tracePoint a β b sym e f g))

/-- Exact rank indicator. No almost-everywhere assumption is made here. -/
def traceFactor (Y : Array36) : ℂ := by
  classical
  exact if IsUnit (gram Y) then 3 else 0

theorem traceFactor_eq (Y : Array36) (h : Yᴴ = Yᵀ) :
    ∑ c, ∑ p, polar Y c p * polar Y c p = traceFactor Y := by
  classical
  by_cases u : IsUnit (gram Y)
  · simpa only [traceFactor,if_pos u] using polarTrace Y u h
  · simp [traceFactor,u,polarZero Y u]

def variableTrace (U : supportSet β b) :=
  ∑ x, (a : ℂ)^4 * bilinear (sampled e f) (sampled e g) x *
    traceFactor (clover β b (e.symm x) U.val)

theorem traceAnyRank (U : supportSet β b) :
    ∑ p, minorAt (experiment a β b sym e) [polarLabel f p] [polarLabel g p] U =
      variableTrace a β b e f g U := by
  let P := fun (p : Fin 6) (x : Fin (N.val^4)) (c : Fin 3) =>
    polar (clover β b (e.symm x) U.val) c p
  exact sixVariable a (sampled e f) (sampled e g) P
    (fun x => traceFactor (clover β b (e.symm x) U.val))
    (fun x => traceFactor_eq _ (cloverReal β b (e.symm x) U.val))

theorem unconditionalTrace (ha : 0 < a) (L : supportSet β b → ℂ)
    (P : Fin 6 → ℂ[X]) (law : ∀ p, HaarLaw a β b sym e [polarLabel f p] [polarLabel g p] L (P p))
    (k : ℕ) :
    let q := fun U => weighed β b L U * (variableTrace a β b e f g U *
      (Contact1655.ordP (Contact1655.layout (N.val^4))
        (blockCharge false _ * flatD e U.val) (blockCharge false _) []).coeff k)
    Integrable (extendZero q) (linkHaar N) ∧
      (∑ p, P p).coeff k = ∫ U, extendZero q U ∂linkHaar N :=
  ambient (linkHaar N) (isClosed_tsupport _).measurableSet
    (varyingSum (experiment a β b sym e) (Contact1655.layout _) _ _ (reciprocal a ha)
      (weighed β b L) (polarLabel f) (polarLabel g) (variableTrace a β b e f g)
      P law (traceAnyRank a β b sym e f g) k)

/- Independent consumer tests by /root/gf2, included as public entry points. -/
section Consumers
variable {N : Side} (a β : ℝ) (b : Faces N) (sym : SymmetricFaces b)
    (e : Site N ≃ Fin (N.val^4))

theorem originalSpectator (es os : List (Tag N)) (L : supportSet β b → ℂ)
    (ok : (space β b).good L) :
    ∃ P, HaarLaw a β b sym e es os L P ∧ ∀ m,
      let F := fun x : supportSet β b =>
        (gaugeDensity β b x.val : ℂ) * L x * literal a β b e es os x.val m
      Integrable (extendZero F) (linkHaar N) ∧
        P.eval m = ∫ U, extendZero F U ∂linkHaar N := by
  obtain ⟨P,h⟩ := haarLaw a β b sym e es os L ok
  refine ⟨P,h,fun m => ?_⟩
  dsimp only
  simp only [literalValue a β b sym e]
  exact ambient (linkHaar N) (isClosed_tsupport _).measurableSet
    ⟨h.integral.atMass m,h.integral.polynomial m⟩

theorem existSix (f g : Profile N) (ha : 0 < a) (L : supportSet β b → ℂ)
    (ok : (space β b).good L)
    (rank : ∀ᵐ U ∂(linkHaar N).comap (Subtype.val : supportSet β b → Bkg N),
      ∀ x, IsUnit (gram (clover β b x U.val))) :
    ∃ (P : Fin 6 → ℂ[X]) (Z : ℂ[X]),
      (∀ p, HaarLaw a β b sym e [polarLabel f p] [polarLabel g p] L (P p)) ∧
      HaarLaw a β b sym e [] [] L Z ∧
      ∑ p, P p = Polynomial.C (traceConstant a e f g) * Z := by
  have words (p : Fin 6) := haarLaw a β b sym e [polarLabel f p] [polarLabel g p] L ok
  choose P law using words
  obtain ⟨Z,vac⟩ := haarLaw a β b sym e [] [] L ok
  exact ⟨P,Z,law,vac,traceHaar a β b sym e f g ha L P Z law vac rank⟩

end Consumers
end Gauge1655
