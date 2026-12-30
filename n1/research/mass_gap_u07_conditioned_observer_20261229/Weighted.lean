import PairObserver.Law

/-! A bound in the original lifted measure, without normalizing by the weight of any individual subset. -/
noncomputable section
namespace PairObserver
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open MeasureTheory Finset Filter
variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
  {L : Type} [Fintype L] [DecidableEq L]
  {p a : Ω → Finset L → ℝ} {B : Set Ω} {t m R H : ℝ}
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Ω → Matrix ι ι ℂ}


theorem weighted [IsFiniteMeasure ν] (b : Bool)
    (hp : ∀ I, Measurable fun ω => p ω I) (ha : ∀ I, Measurable fun ω => a ω I)
    (hb : MeasurableSet B) (ht : 0 ≤ t)
    (h : ∀ᵐ ω ∂ν, ∃ C : Catalog (K ω) (p ω) m R, C.price = a ω)
    (u : ∀ᵐ ω ∂ν, total (p ω) b ≤ H)
    (v : ∀ j, Integrable (fun ω => total (p ω) j) ν) :
    Integrable (rejected p a b B t) ν ∧
    m * t^2 * (∫ ω, rejected p a b B t ω ∂ν) ≤
      ν.real B * (m * t^2 * H) +
      2 * m * (∫ ω, total (p ω) b ∂ν) +
      4 * R^2 * Fintype.card L * (∫ ω, total (p ω) (!b) ∂ν) := by
  have w := loss_integrable (ν:=ν) (t:=t) b hp ha hb
    (h.mono fun _ ⟨C,_⟩ => C.pos) (v b)
  have x := (integrable_const (μ:=ν) (m * t^2 * H)).indicator hb
  have y := (v b).const_mul (2*m)
  have z := (v (!b)).const_mul (4 * R^2 * Fintype.card L)
  refine ⟨w,?_⟩
  have d := integral_mono_ae (w.const_mul (m*t^2)) (x.add (y.add z)) (by
    filter_upwards [h,u] with ω i j
    obtain ⟨C,c⟩ := i
    have e := C.tail b ht
    rw [c] at e
    exact loss_majorant b C.mass C.pos j e)
  rw [integral_add' x (y.add z), integral_add' y z,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_indicator_const _ hb,
    smul_eq_mul] at d
  rwa [add_assoc]

#print axioms PairObserver.weighted

end PairObserver
end
