import SectorGap.RealAxis
import SectorGap.Calibration

/-!
# The real periodic reading and the square on A

Keep the actual undivided integral, vacuum denominator, normalizing
profiles and the same refinement in both limits. No assertion about
the sign of a general Euclidean pair is made here.
-/

noncomputable section
open scoped Topology
open GoT LatticeGap LatticeGap.Xi LatticeDag LatticeDag.Xi MeasureTheory Filter

namespace SectorGap

variable {P : Programme} {X : Auxiliary P} {b : ℂ} {V : Label} {δ : ℝ}

/-- A ratio on the literal profiles and iterated limits on all the
allowed profiles. The lower bound precedes any choice of a sector. -/
def Response (X : Auxiliary P) (s : Selection P.R) (V : Label) (δ t : ℝ) : Prop :=
  0 < δ ∧ δ ≤ t ∧
  ∃ u v : ℝ, 0 < u ∧ 0 < v ∧ (∫ x, X.f x) = (u:ℂ) ∧ (∫ x, X.g x) = (v:ℂ) ∧
    (∀ᶠ i in atTop, ∀ᶠ N in atTop, 0 < partition X i N ∧
      δ * (u * v) * partition X i N ≤ inserted X i N) ∧
    ∃ q e : ℕ → ℕ, StrictMono q ∧ StrictMono e ∧
      Tendsto (fun k : ℕ × ℕ => inserted X (s.p (q k.1)) (s.c (e k.2)) /
        partition X (s.p (q k.1)) (s.c (e k.2))) boxes (𝓝 (t * u * v)) ∧
      (∀ f g : Test, TimeOrdered ![f,g] →
        IterLim (fun i N => corrA P.R (s.p (q i)) (s.c (e N)) [(V,f),(V,g)])
          ((t:ℂ) * (∫ x, f x) * ∫ x, g x)) ∧
      (∀ f g : Test, SepP X.d [f,g] →
        IterLim (fun i N => X.pair (s.p (q i)) (s.c (e N)) f g)
          ((t:ℂ) * (∫ x, f x) * ∫ x, g x))

theorem FixedPlus.response (k : FixedPlus X b V δ) (s : Selection P.R)
    (en : EnergyZero (P.limit s).T) {S ξ} (ring : RingAt (P.limit s).T S ξ) :
    ((b^2 * ξ).re : ℂ) = b^2 * ξ ∧ Response X s V δ (b^2 * ξ).re := by
  obtain ⟨hl,q,e,hq,he,a,p⟩ := k.law s en S ξ ring
  obtain ⟨u,v,hu,hv,eu,ev,finite⟩ := k.margin
  obtain ⟨w,inner,outer⟩ := p X.f X.g X.sep
  rw [eu,ev] at outer
  have lim : Tendsto (fun j : ℕ × ℕ => X.pair (s.p (q j.1)) (s.c (e j.2)) X.f X.g)
      boxes (𝓝 (b^2 * ξ * (u:ℂ) * (v:ℂ))) := Point.successive inner outer
  have im : (b^2 * ξ).im = 0 :=
    real_from_response hu hv lim fun _ => by rw [ratio,Complex.ofReal_im]
  have real : ((b^2 * ξ).re : ℂ) = b^2 * ξ := Complex.ext rfl (by rw [Complex.ofReal_im,im])
  refine ⟨real,k.pos,hl,u,v,hu,hv,eu,ev,finite,q,e,hq,he,?_,?_,?_⟩
  · have z := (Complex.continuous_re.tendsto _).comp lim
    simpa only [Function.comp_def,ratio,Complex.ofReal_re,Complex.ofReal_im,
      Complex.mul_re,mul_zero,sub_zero] using z
  · intro f g ord
    rw [real]
    exact a f g ord
  intro f g sep
  rw [real]
  exact p f g sep

end SectorGap

#print axioms SectorGap.FixedPlus.response
