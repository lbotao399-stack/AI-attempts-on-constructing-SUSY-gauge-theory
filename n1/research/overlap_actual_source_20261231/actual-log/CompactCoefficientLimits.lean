import ConnectedLogIdentities

/-! Compact-cell finite-net uniformity and finite-polynomial transfer from
ALREADY SUBTRACTED Z to its literal connected logarithm. Source bounds are
supplied on translated Z coefficients, not on C or PC. -/
set_option autoImplicit false
noncomputable section
namespace Step17Prep.Log
open Filter Set Step17Prep.Subset Step17Prep.Exponent
open scoped Topology BigOperators
variable {I X : Type} {l : Filter I}

/-- The concrete finite-net argument in Translations §3. A common eventual
modulus and pointwise convergence on the compact cell suffice; the limiting
modulus follows by closed inequalities. No uniform convergence is assumed. -/
theorem uniform_of_equi [PseudoMetricSpace X] [l.NeBot]
    (s : Set X) (hs : IsCompact s) (fn : I → X → ℂ) (f : X → ℂ)
    (hpoint : ∀ x ∈ s,Tendsto (fun i => fn i x) l (𝓝 (f x)))
    (hequi : ∀ ε>0, ∃ δ>0, ∀ᶠ i in l, ∀ x ∈ s, ∀ y ∈ s, dist x y < δ → dist (fn i x) (fn i y) < ε) :
    ∀ ε>0, ∀ᶠ i in l, ∀ x ∈ s, ‖fn i x-f x‖ < ε := by
  intro ε hε
  have hε4 : 0 < ε/4 := by positivity
  obtain ⟨δ,hδ,hmod⟩ := hequi _ hε4
  have hlim (x : X) (hx : x∈s) (y : X) (hy : y∈s) (hd : dist x y < δ) :
      dist (f x) (f y) ≤ ε/4 := by
    apply le_of_tendsto ((hpoint x hx).dist (hpoint y hy))
    exact hmod.mono (fun i hi => (hi x hx y hy hd).le)
  obtain ⟨t,hts,htfinite,hcover⟩ := finite_cover_balls_of_compact hs hδ
  have hnear : ∀ᶠ i in l, ∀ y∈t, dist (fn i y) (f y) < ε/4 := by
    apply htfinite.eventually_all.mpr
    intro y hy
    exact Metric.tendsto_nhds.mp (hpoint y (hts hy)) _ hε4
  filter_upwards [hmod,hnear] with i hi hn
  intro x hx
  have hc := hcover hx
  simp only [mem_iUnion] at hc
  obtain ⟨y,hy,hd⟩ := hc
  have hdist := Metric.mem_ball.mp hd
  have h1 := hi x hx y (hts hy) hdist
  have h2 := hn y hy
  have h3 := hlim x hx y (hts hy) hdist
  rw [dist_comm] at h3
  rw [← dist_eq_norm]
  linarith [dist_triangle (fn i x) (fn i y) (f x),dist_triangle (fn i y) (f y) (f x)]

/-- Uniform coefficient limit with an eventual uniform bound on the finite
values (the translated jet estimates of the physical source give this). -/
structure UniformData (s : Set X) (l : Filter I) (fn : I → X → ℂ) (f : X → ℂ) : Prop where
  bound : ∃ B : ℝ, 0≤B ∧ ∀ᶠ i in l, ∀ x∈s, ‖fn i x‖ ≤ B
  unif : ∀ ε>0, ∀ᶠ i in l, ∀ x∈s, ‖fn i x-f x‖ < ε

namespace UniformData
variable {s : Set X} {fn gn : I → X → ℂ} {f g : X → ℂ}

theorem const (s : Set X) (l : Filter I) (z : ℂ) : UniformData s l (fun _ _ => z) (fun _ => z) := by
  refine ⟨⟨‖z‖,norm_nonneg _,Filter.Eventually.of_forall (fun _ _ _ => le_rfl)⟩,?_⟩
  intro ε hε
  exact Filter.Eventually.of_forall (fun _ _ _ => by simpa using hε)

theorem pointwise (h : UniformData s l fn f) (x : X) (hx : x∈s) :
    Tendsto (fun i => fn i x) l (𝓝 (f x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  exact (h.unif ε hε).mono (fun i hi => by simpa only [dist_eq_norm] using hi x hx)

theorem limit_bound [l.NeBot] (h : UniformData s l fn f) (B : ℝ)
    (hB : ∀ᶠ i in l, ∀ x∈s, ‖fn i x‖ ≤ B) : ∀ x∈s, ‖f x‖ ≤ B := by
  intro x hx
  exact le_of_tendsto (continuous_norm.continuousAt.tendsto.comp (h.pointwise x hx))
    (hB.mono fun i hi => hi x hx)

theorem add (h : UniformData s l fn f) (hg : UniformData s l gn g) :
    UniformData s l (fun i x => fn i x+gn i x) (fun x => f x+g x) := by
  obtain ⟨A,hA,hb⟩ := h.bound
  obtain ⟨B,hB,hc⟩ := hg.bound
  constructor
  · refine ⟨A+B,add_nonneg hA hB,?_⟩
    filter_upwards [hb,hc] with i hi hj
    exact fun x hx => (norm_add_le _ _).trans (add_le_add (hi x hx) (hj x hx))
  · intro ε hε
    have hε2 : 0<ε/2 := by positivity
    filter_upwards [h.unif _ hε2,hg.unif _ hε2] with i hi hj
    intro x hx
    have he : fn i x+gn i x-(f x+g x) = (fn i x-f x)+(gn i x-g x) := by ring
    rw [he]
    exact (norm_add_le _ _).trans_lt (by linarith [hi x hx,hj x hx])

theorem neg (h : UniformData s l fn f) : UniformData s l (fun i x => -fn i x) (fun x => -f x) := by
  obtain ⟨A,hA,hb⟩ := h.bound
  constructor
  · exact ⟨A,hA,hb.mono fun i hi x hx => by simpa using hi x hx⟩
  · intro ε hε
    exact (h.unif ε hε).mono (fun i hi x hx => by
      rw [show -fn i x - (-f x) = -(fn i x-f x) by ring,norm_neg]
      exact hi x hx)

theorem sub (h : UniformData s l fn f) (hg : UniformData s l gn g) :
    UniformData s l (fun i x => fn i x-gn i x) (fun x => f x-g x) := by simpa only [sub_eq_add_neg] using h.add hg.neg

theorem mul [l.NeBot] (h : UniformData s l fn f) (hg : UniformData s l gn g) :
    UniformData s l (fun i x => fn i x*gn i x) (fun x => f x*g x) := by
  obtain ⟨A,hA,hb⟩ := h.bound
  obtain ⟨B,hB,hc⟩ := hg.bound
  have hlim := h.limit_bound A hb
  constructor
  · refine ⟨A*B,mul_nonneg hA hB,?_⟩
    filter_upwards [hb,hc] with i hi hj
    intro x hx
    rw [norm_mul]
    exact mul_le_mul (hi x hx) (hj x hx) (norm_nonneg _) hA
  · intro ε hε
    let δ := ε/(A+B+1)
    have hδ : 0<δ := by dsimp [δ]; positivity
    have hδeq : δ*(A+B+1)=ε := by dsimp [δ]; field_simp
    have hsmall : δ*(A+B)<ε := by nlinarith
    filter_upwards [hc,h.unif _ hδ,hg.unif _ hδ] with i hi he1 he2
    intro x hx
    have he : fn i x*gn i x-f x*g x = (fn i x-f x)*gn i x + f x*(gn i x-g x) := by ring
    rw [he]
    calc
      _ ≤ ‖(fn i x-f x)*gn i x‖ + ‖f x*(gn i x-g x)‖ := norm_add_le _ _
      _ = ‖fn i x-f x‖*‖gn i x‖ + ‖f x‖*‖gn i x-g x‖ := by simp only [norm_mul]
      _ ≤ δ*B+A*δ := add_le_add
        (mul_le_mul (he1 x hx).le (hi x hx) (norm_nonneg _) hδ.le)
        (mul_le_mul (hlim x hx) (he2 x hx).le (norm_nonneg _) hA)
      _ < ε := by nlinarith

end UniformData

/-- Source jet bounds supply a common bound and modulus for each translated Z
coefficient; compactness and pointwise convergence give this UniformData. -/
theorem uniformData_of_equi [PseudoMetricSpace X] [l.NeBot]
    (s : Set X) (hs : IsCompact s) (fn : I → X → ℂ) (f : X → ℂ)
    (hpoint : ∀ x∈s,Tendsto (fun i => fn i x) l (𝓝 (f x)))
    (hequi : ∀ ε>0, ∃ δ>0, ∀ᶠ i in l, ∀ x∈s, ∀ y∈s, dist x y<δ → dist (fn i x) (fn i y)<ε)
    (hbound : ∃ B : ℝ,0≤B ∧ ∀ᶠ i in l,∀ x∈s,‖fn i x‖≤B) :
    UniformData s l fn f := ⟨hbound,uniform_of_equi s hs fn f hpoint hequi⟩

variable {L : Type} [l.NeBot]

/-- Uniform data pass through the same signed positional convolution. -/
theorem uniform_conv (s : Set X) (grade : L → Bool) (Fn Gn : I → X → Coeff L) (F G : X → Coeff L)
    (hf : ∀ w, UniformData s l (fun i x => Fn i x w) (fun x => F x w))
    (hg : ∀ w, UniformData s l (fun i x => Gn i x w) (fun x => G x w)) (w : List L) :
    UniformData s l (fun i x => conv grade (Fn i x) (Gn i x) w) (fun x => conv grade (F x) (G x) w) := by
  unfold conv correctedValue
  generalize splits grade w = ps
  induction ps with
  | nil => exact UniformData.const s l 0
  | cons p ps ih =>
    simp only [List.map_cons,List.sum_cons]
    exact (((UniformData.const s l p.sign).mul (hf p.removed)).mul (hg p.kept)).add ih

theorem uniform_power (s : Set X) (grade : L → Bool) (Dn : I → X → Coeff L) (D : X → Coeff L)
    (hD : ∀ w,UniformData s l (fun i x => Dn i x w) (fun x => D x w)) (n : ℕ) :
    ∀ w, UniformData s l (fun i x => power grade (Dn i x) n w) (fun x => power grade (D x) n w) := by
  induction n with
  | zero => intro w; exact UniformData.const s l (oneCoeff w)
  | succ n ih =>
    intro w
    exact uniform_conv s grade Dn (fun i x => power grade (Dn i x) n) D (fun x => power grade (D x) n) hD ih w

/-- Crucial compact-cell polynomial transfer: uniform translated Z data on
all positional subwords imply the same bounded uniform data for log Z. -/
theorem uniform_log (s : Set X) (grade : L → Bool) (Zn : I → X → Coeff L) (Z : X → Coeff L)
    (hZ : ∀ w, UniformData s l (fun i x => Zn i x w) (fun x => Z x w)) (w : List L) :
    UniformData s l (fun i x => actualLog grade (Zn i x) w) (fun x => actualLog grade (Z x) w) := by
  have ha : ∀ t,UniformData s l (fun i x => aug (Zn i x) t) (fun x => aug (Z x) t) := by
    intro t
    exact (hZ t).sub (UniformData.const s l (oneCoeff t))
  unfold actualLog
  simp_rw [truncLog_apply]
  generalize Finset.range w.length = ns
  induction ns using Finset.induction_on with
  | empty => exact UniformData.const s l 0
  | @insert n ns hn ih =>
    simp only [Finset.sum_insert hn]
    exact ((UniformData.const s l (((-1:ℂ)^n)*((n+1:ℕ):ℂ)⁻¹)).mul
      (uniform_power s grade _ _ ha (n+1) w)).add ih

#print axioms uniform_of_equi
#print axioms UniformData.mul
#print axioms uniformData_of_equi
#print axioms uniform_conv
#print axioms uniform_power
#print axioms uniform_log
end Step17Prep.Log
