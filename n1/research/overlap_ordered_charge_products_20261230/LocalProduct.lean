import LocalTwist
import RateSpace

/-!
# Replacement of one largest localized factor

The other letters may include genuine global charges. Only the suffix is
put in local form. This keeps the original order of all moving letters.
-/
noncomputable section
open Filter
namespace LocalCharge
variable {I E : Type} [AddCommGroup E] [Module ℂ E]

variable {P : Gauge E} {f : Filter I} {B r : I → ℝ} {L : Set (Family I E)}

theorem poly_act (hb : ∀ᶠ i in f, 0 ≤ B i) (hL : ∀ A ∈ L, P.Moderate f B A)
    {D} (hd : Poly L D) {x : I → E} (hx : P.Small f B r x) :
    P.Small f B r (fun i => D i (x i)) := by
  induction hd generalizing x with
  | gen ha => exact (hL _ ha).act hb hx
  | unit => exact hx
  | plus _ _ ia ib => exact Gauge.Small.add hb (ia hx) (ib hx)
  | mul _ _ ia ib => exact ia (ib hx)
  | scalar c _ ia => exact Gauge.Small.scale c (ia hx)

/-- A local polynomial or a global letter with a graph bound. -/
def Safe (P : Gauge E) (f : Filter I) (B : I → ℝ) (L : Set (Family I E)) (Ω : E)
    (A : Family I E) : Prop :=
  Allowed L Ω A ∧ (Poly L A ∨ P.Moderate f B A)

/-- Data needed at one maximal index. The estimates on generators
are pointwise in each fixed polynomial, not uniform in the degree. -/
structure Step (P : Gauge E) (f : Filter I) (B r : I → ℝ) (Ω : E)
    (L : Set (Family I E)) (X : Family I E) : Prop where
  nonneg : ∀ᶠ i in f, 0 ≤ B i
  growth : ∀ A ∈ L, P.Moderate f B A
  locality : ∀ A ∈ L, Slides f L X A
  vacuum : P.Small f B r (fun i => X i Ω)

variable {Ω : E} {X : Family I E}

theorem Step.suffix (s : Step P f B r Ω L X)
    (w : List (Family I E)) (hw : ∀ A ∈ w, Allowed L Ω A) :
    P.Small f B r (fun i => X i (w.prod i Ω)) := by
  obtain ⟨D, hd, eq⟩ := normal_order Ω w hw
  obtain ⟨A, ha, ae⟩ := slides_poly s.locality hd
  apply (poly_act s.nonneg s.growth ha s.vacuum).congr
  filter_upwards [ae] with i hi
  rw [eq]
  exact DFunLike.congr_fun hi.symm Ω

theorem Step.pass_prefix (s : Step P f B r Ω L X)
    {A} (ha : Safe P f B L Ω A) {x : I → E} (hx : P.Small f B r x) :
    P.Small f B r (fun i => A i (x i)) := by
  rcases ha.2 with loc | cost
  · exact poly_act s.nonneg s.growth loc hx
  exact cost.act s.nonneg hx

#print axioms LocalCharge.poly_act
#print axioms LocalCharge.Safe
#print axioms LocalCharge.Step
#print axioms LocalCharge.Step.suffix
#print axioms LocalCharge.Step.pass_prefix
end LocalCharge
