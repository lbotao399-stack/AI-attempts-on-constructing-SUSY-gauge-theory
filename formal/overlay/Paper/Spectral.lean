import Paper.Interaction

/-! # One positive spectral profile rules out a power limit

The comparison in Interaction.no_power follows from the spectral
representation and a single test nonzero on a cap of the forward cone.
There are no assumptions on the rate of growth of the spectral mass at
high energy beyond integrability of the fixed Schwartz pairs. -/
namespace Paper.Interaction
open Filter MeasureTheory
open scoped Topology SchwartzMap
noncomputable section

private lemma scalar {x y a b z E s t r ε : ℝ}
    (u : 0 ≤ x) (v : 0 ≤ y) (p : x ≤ a) (q : y ≤ b)
    (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) (he : 0 < ε) (h : 1 ≤ 2*ε*(t*r)^2)
    (cap : s*E ≤ r → 1/2 ≤ z) :
    (t*s)^8*(x*y) ≤ (4*a*b*t^8)*(s^8*z^2) +
      ε*((t*s)^8*(t*s*E*x)^2+(t*s)^8*(t*s*E*y)^2) := by
  have a0 := u.trans p
  have b0 := v.trans q
  rcases le_or_gt (s*E) r with l|l
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    have g : x*y ≤ 4*a*b*z^2 := by
      have z1 : 1 ≤ 4*z^2 := by nlinarith [cap l]
      exact (mul_le_mul p q v a0).trans
        ((le_mul_of_one_le_right (mul_nonneg a0 b0) z1).trans (le_of_eq (by ring)))
    exact (mul_le_mul_of_nonneg_left g (by positivity : 0 ≤ (t*s)^8)).trans (le_of_eq (by ring))
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    have e : t*r ≤ t*s*E := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left l.le ht.le
    have f : 1 ≤ 2*ε*(t*s*E)^2 := h.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) e 2) (by positivity))
    have g : x*y ≤ ε*((t*s*E*x)^2+(t*s*E*y)^2) := by
      nlinarith [mul_le_mul_of_nonneg_right f (show 0 ≤ x^2+y^2 by positivity),sq_nonneg (x-y)]
    exact (mul_le_mul_of_nonneg_left g (by positivity : 0 ≤ (t*s)^8)).trans (le_of_eq (by ring))

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
variable {T : QuantumTheory} (Ω : T.domain)

/-- Data of the connected positive scalar two-point function.
The wave is the Fourier transform evaluated at the scaled momentum.
The energy is its time component before scaling. -/
structure Spectrum (μ : Measure X) (Ω : T.domain) where
  energy : X → ℝ
  wave : 𝓢(Space,ℂ) → ℝ → X → ℂ
  adj : 𝓢(Space,ℂ) → 𝓢(Space,ℂ)
  onto : Function.Surjective adj
  bounded : ∀ f, ∃ A : ℝ, ∀ s > 0, ∀ p, ‖wave f s p‖ ≤ A
  moment : ∀ f, ∃ u, ∀ s > 0, ∀ p, ‖wave u s p‖^2=(s*energy p*‖wave f s p‖)^2
  integrable : ∀ f g s, 0 < s → Integrable (fun p => star (wave f s p)*wave g s p) μ
  pair : ∀ f g s, 0 < s →
    T.twoPoint Ω (scaled (adj f) s) (scaled g s) =
      (s^8:ℝ) • ∫ p, star (wave f s p)*wave g s p ∂μ

namespace Spectrum
variable {Ω} (P : Spectrum μ Ω)

lemma diagonal (f : 𝓢(Space,ℂ)) {s : ℝ} (hs : 0 < s) :
    ‖T.twoPoint Ω (scaled (P.adj f) s) (scaled f s)‖ = ∫ p, s^8*‖P.wave f s p‖^2 ∂μ := by
  have e (x : ℂ) : star x*x=((‖x‖^2:ℝ):ℂ) := by
    rw [mul_comm,← Complex.normSq_eq_norm_sq]
    exact Complex.mul_conj _
  rw [P.pair _ _ _ hs,norm_smul]
  simp only [e,integral_complex_ofReal]
  rw [Complex.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _),Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ s^8),integral_const_mul]

lemma norm_int (f : 𝓢(Space,ℂ)) {s : ℝ} (hs : 0 < s) :
    Integrable (fun p => s^8*‖P.wave f s p‖^2) μ := by
  have h := (P.integrable f f s hs).norm.const_mul (s^8)
  simpa only [norm_mul,norm_star,pow_two] using h

/-- The comparison holds at every positive scale. The time-weighted tests
u and w are selected before the tail tolerance ε. -/
theorem compare (G : 𝓢(Space,ℂ)) {r : ℝ} (hr : 0 < r)
    (cap : ∀ s > 0, ∀ p, s*P.energy p ≤ r → 1/2 ≤ ‖P.wave G s p‖) :
    ∀ f g : 𝓢(Space,ℂ), ∃ u v w z : 𝓢(Space,ℂ), ∀ ε : ℝ, 0 < ε →
      ∃ t C : ℝ, 0 < t ∧ ∀ s : ℝ, 0 < s →
        ‖T.twoPoint Ω (scaled f (t*s)) (scaled g (t*s))‖ ≤
        C * ‖T.twoPoint Ω (scaled (P.adj G) s) (scaled G s)‖ +
        ε * (‖T.twoPoint Ω (scaled u (t*s)) (scaled v (t*s))‖ +
          ‖T.twoPoint Ω (scaled w (t*s)) (scaled z (t*s))‖) := by
  intro F g
  obtain ⟨f,rfl⟩ := P.onto F
  obtain ⟨a,p⟩ := P.bounded f
  obtain ⟨b,q⟩ := P.bounded g
  obtain ⟨u,h⟩ := P.moment f
  obtain ⟨w,k⟩ := P.moment g
  refine ⟨P.adj u,u,P.adj w,w,fun ε he => ?_⟩
  let t := √(1/(2*ε))/r
  have ht : 0 < t := by unfold t; positivity
  have e : 1 ≤ 2*ε*(t*r)^2 := by
    unfold t
    rw [div_mul_cancel₀ _ hr.ne',Real.sq_sqrt (by positivity)]
    exact le_of_eq (by field_simp)
  refine ⟨t,4*a*b*t^8,ht,fun s hs => ?_⟩
  have ts := mul_pos ht hs
  rw [P.diagonal _ hs,P.diagonal _ ts,P.diagonal _ ts,P.pair _ _ _ ts,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ (t*s)^8)]
  refine (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)).trans ?_
  have i := P.norm_int u ts
  have j := P.norm_int w ts
  rw [← integral_const_mul,← integral_add i j,← integral_const_mul,← integral_const_mul]
  erw [← integral_add ((P.norm_int G hs).const_mul (4*a*b*t^8)) ((i.add j).const_mul ε)]
  apply integral_mono ((P.integrable f g _ ts).norm.const_mul _) (((P.norm_int G hs).const_mul _).add
    ((i.add j).const_mul ε))
  intro x
  simp only [Pi.add_apply,norm_mul,norm_star,h _ ts,k _ ts]
  exact scalar (norm_nonneg _) (norm_nonneg _) (p _ ts x) (q _ ts x) hr hs ht he e (cap s hs x)

/-- A single nonzero logarithmic reading on a sequence, with the
positive spectral representation, implies both scalar clauses of the
literal target. No bound on a family of Euclidean profiles is imposed. -/
theorem one_pair (G : 𝓢(Space,ℂ)) {r : ℝ} (hr : 0 < r)
    (cap : ∀ u > 0, ∀ p, u*P.energy p ≤ r → 1/2 ≤ ‖P.wave G u p‖)
    {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝[>] 0)) {A : ℂ} (ne : A ≠ 0)
    (h : Tendsto (fun i => ((s i ^ (-2:ℝ) * (Real.log (s i))^2 : ℝ) : ℂ) *
      T.twoPoint Ω (scaled (P.adj G) (s i)) (scaled G (s i))) atTop (𝓝 A)) :
    (∃ f g, T.twoPoint Ω f g ≠ 0) ∧
    (¬ ∃ (d : ℝ) (L : 𝓢(Space,ℂ) → 𝓢(Space,ℂ) → ℂ), (∃ f g, L f g ≠ 0) ∧
      ∀ (f g : 𝓢(Space,ℂ)) (f' g' : ℝ → 𝓢(Space,ℂ)),
        (∀ s > 0, ∀ x, f' s (s • x) = f x) → (∀ s > 0, ∀ x, g' s (s • x) = g x) →
        Tendsto (fun s => (s ^ (-d) : ℝ) * T.twoPoint Ω (f' s) (g' s)) (𝓝[>] 0) (𝓝 (L f g))) := by
  refine no_power Ω hs (P.adj G) G ne h ?_
  intro f g
  obtain ⟨u,v,w,z,b⟩ := P.compare G hr cap f g
  refine ⟨u,v,w,z,fun ε he => ?_⟩
  obtain ⟨t,C,ht,c⟩ := b ε he
  exact ⟨t,C,ht,(tendsto_nhdsWithin_iff.mp hs).2.mono fun _ hi => c _ hi⟩

end Spectrum
end
end Paper.Interaction
