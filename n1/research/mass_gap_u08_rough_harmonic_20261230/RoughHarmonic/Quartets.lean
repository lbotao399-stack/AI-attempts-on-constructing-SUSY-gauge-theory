import RoughHarmonic.Transfer

/-!
# The two balanced low quartets

Cayley singular values and both sets of heights live on the very
same measured space. The small mass parameter is aρ everywhere.
-/
open MeasureTheory Set
namespace RoughHarmonic
variable {Θ : Type*}

/-- Equations on the enlarged box, without an inverse at any zero. -/
structure Quartet (Θ : Type*) (a ρ : ℝ) where
  s : Θ → ℝ
  c : Θ → ℝ
  d : Θ → ℝ
  cayley : ∀ x, c x ^ 2 * (1 + (a * s x)^2) = (a * s x)^2
  massive : ∀ x, d x ^ 2 = c x ^ 2 + (a*ρ)^2 * (1 - c x ^ 2)
  low : ∀ x, (a * s x)^2 ≤ 1

variable {a ρ : ℝ} (L H : Quartet Θ a ρ)

def lowPf (x : Θ) : ℝ := L.d x ^ 2 * H.d x ^ 2

def exceptional (κ r : ℝ) : Set Θ := {x | L.s x * H.s x ≤ κ * r^2}

theorem height_bounds (x : Θ) :
    (a * L.s x)^2 / 2 ≤ L.d x ^ 2 ∧
    L.d x ^ 2 ≤ a^2 * (L.s x ^ 2 + ρ^2) :=
  HarmonicPencil.massive_height _ _ _ _ _ (L.cayley x) (L.massive x) (L.low x)

theorem low_floor (κ r : ℝ) (hκ : 0 ≤ κ)
    (x : Θ) (hx : x ∉ exceptional L H κ r) :
    a^4 * κ^2 / 4 * r^4 ≤ lowPf L H x := by
  change ¬ L.s x * H.s x ≤ κ * r^2 at hx
  have h := HarmonicPencil.low_pf_floor a _ _ _ _ (κ*r^2)
    (by positivity) (le_of_not_ge hx) (height_bounds L x).1 (height_bounds H x).1
  exact le_trans (le_of_eq (by ring)) h

theorem low_mark (b D : ℝ) (hb : 0 ≤ b) (P : Θ → ℝ) (x : Θ)
    (hP : L.d x ^ 2 * P x ≤ a^2 * b) (hD : H.s x ^ 2 + ρ^2 ≤ D) :
    lowPf L H x * P x ≤ a^4 * b * D := by
  have h := HarmonicPencil.paired_source a ρ _ _ _ _ (a^2*b)
    (by positivity) hP (height_bounds H x).2
  refine h.trans ?_
  rw [show a^2*b*a^2 = a^4*b by ring]
  exact mul_le_mul_of_nonneg_left hD (by positivity)

/-- In the unmarked case only the massless event is needed. -/
theorem event_price (x : Θ) (u : ℝ) (hc : L.c x ^ 2 ≤ (a*u)^2) :
    L.d x ^ 2 * 1 ≤ a^2 * (u^2 + ρ^2) := by
  rw [L.massive, mul_one]
  nlinarith only [hc, mul_nonneg (sq_nonneg (a*ρ)) (sq_nonneg (L.c x))]

variable [MeasurableSpace Θ] {μ : Measure Θ} [IsFiniteMeasure μ]

/-- Use b for the two-line price after multiplying by d₁²/a².
The right side has no power of the lattice spacing. -/
theorem two_lines (w P : Θ → ℝ) (event : Set Θ) (r κ b D V : ℝ)
    (ha : 0 < a) (hr : 0 < r) (hκ : 0 < κ) (hb : 0 ≤ b) (hD : 0 ≤ D)
    (hw : ∀ y, 0 ≤ w y) (hv : Integrable (fun y => w y * lowPf L H y) μ)
    (hd : MeasurableSet (exceptional L H κ r))
    (hbad : μ.real (exceptional L H κ r) ≤ r^4/4)
    (he : MeasurableSet event) (hvol : μ.real event ≤ V)
    (ht : ∀ x ∈ event, LocalTest μ w x r)
    (hi : IntegrableOn (fun x => w x * lowPf L H x * P x) event μ)
    (hP : ∀ x ∈ event, L.d x ^ 2 * P x ≤ a^2 * b)
    (hheight : ∀ x ∈ event, H.s x ^ 2 + ρ^2 ≤ D) :
    (∫ x in event, w x * lowPf L H x * P x ∂μ) ≤
      (8 * V * b * D / (κ^2 * Real.exp (-1) * r^8)) * ∫ y, w y * lowPf L H y ∂μ := by
  have hs (x) (hx : x ∈ event) :
      w x * lowPf L H x * P x ≤ (a^4 * b * D) * w x := by
    rw [mul_assoc, mul_comm (a^4 * b * D)]
    exact mul_le_mul_of_nonneg_left (low_mark L H b D hb P x (hP x hx) (hheight x hx)) (hw x)
  have hm := marked_bound (exceptional L H κ r) event w (lowPf L H) _
    (a^4 * κ^2 / 4) r V (a^4*b*D) (by positivity) hr (by positivity) hw
    (fun x => by unfold lowPf; positivity) hv hd hbad (low_floor L H κ r hκ.le)
    he hvol ht hi hs
  refine hm.trans_eq ?_
  congr 1
  field_simp
  ring

end RoughHarmonic

#print axioms RoughHarmonic.height_bounds
#print axioms RoughHarmonic.low_floor
#print axioms RoughHarmonic.low_mark
#print axioms RoughHarmonic.event_price
#print axioms RoughHarmonic.two_lines
