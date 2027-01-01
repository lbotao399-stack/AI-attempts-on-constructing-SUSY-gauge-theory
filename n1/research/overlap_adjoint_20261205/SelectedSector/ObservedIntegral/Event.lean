import ObservedIntegral.Uncut

/-! Impose the tail event only where a centered differentiated contribution is nonzero. No tail estimate in a neighborhood of the parameter is needed. -/
namespace XuGap.ObservedIntegral
noncomputable section
open scoped BigOperators

open GroupedPaths MagneticGrid Matrix Filter Topology MeasureTheory
open KernelJets (Variation energy reading domination major measured_reading major_integrable integrable_near)
open scoped ENNReal ContDiff
variable {γ ι κ χ : Type} [Fintype γ] [Fintype ι] [DecidableEq ι]
    [Fintype χ] {chart : Set (ι → ℝ)}
    {β : ℂ} {Kc Dc a R S : ℝ} {k : ℕ} {e : κ × χ ↪ ι}
    {Q C : Matrix ι ι ℝ} {d : γ → ι → ℝ} {x : γ → ℝ}
    {ratio : γ → (ι → ℝ) → ℂ} {mark : (ι → ℝ) → ℂ}
    (data : GaussianData Q C β Kc Dc a R S k e d x ratio mark chart)
open WickJets
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℕ} {u : E} {D B : ℝ} {P : chart → ℝ}
    {f : chart → E → ℂ} (p : Variation K u D P f)
    (domain : MeasurableSet chart) (hb : 0 ≤ B)
    (price : ∀ z, P z ≤ B * ∏ g, ratioPrice d x g z.val)
open ActualFiniteSU2OverlapU01
open OrderedLinks (flow flow_eq expansion chain turn regular successive ordered slots slices)
variable {m n : ℕ} {V : Config m} {h : Fin n → Link m → Fin 3 → ℝ}
    {g : Config m → ℂ} {F : chart → Config m → ℂ}
variable {Z : chart → (Fin n → ℝ) → ℂ}
    (same : ∀ᶠ w in 𝓝 (0:Fin n → ℝ), ∀ y, Z y w = F y (ordered (slots h) V 1 w))
    (v : Variation K 0 D P Z) (le : n ≤ K)
variable [Fintype κ] {Out : Type} [Fintype Out] {G : Out → chart → Config m → ℂ}
    {W : Out → chart → ℝ}
    (pay : ∀ y, ∑ i, W i y ≤ B * ∏ g, ratioPrice d x g y.val)
    (germs : ∀ i, MovingRatios.Germ K V h D (W i) (G i))
open MovingIntegral (Estimate value jet outputs)
variable {J : Type} (coord : J × χ ↪ ι) (old : Finset J)
    (live : ∀ y i, successive 1 (G i y) h V ≠ 0 → ∀ j ∈ old, Guarded.large coord R y.val j)

omit [Fintype κ] in
include data in
theorem restrict :
    GaussianData Q C β Kc Dc a R S k (Guarded.embed coord old) d x ratio mark
      (Guarded.domain coord old R chart) := by
  refine ⟨data.positive,data.realPart,data.pos,data.inverse,data.cap,data.tail,data.tilt,
    data.nn,data.price,data.rows,data.small,data.coeff,?_,?_,?_⟩
  · exact fun _ hy j => hy.2 j.val j.property
  · exact fun i z hz => data.ratioBound i z hz.1
  exact fun z hz => data.scoreBound z hz.1

omit [DecidableEq ι] [Fintype ι] in
include live in
theorem vanishes (z : ι → ℝ) (hz : z ∉ Guarded.domain coord old R chart) :
    allOutputs (outputs G V h) z = 0 := by
  classical
  by_cases hy : z ∈ chart
  · have b (i : Out) : outputs G V h i z = 0 := by
      simp only [outputs,clipped,dif_pos hy]
      exact by_contra fun e => hz ⟨hy,live ⟨z,hy⟩ i e⟩
    simp [allOutputs,b]
  simp [allOutputs,outputs,clipped,hy]

include data domain hb pay germs le live in
theorem localize (hd : 0 ≤ D) :
    Estimate Q β V h G (integralPrice β Kc Dc a R 1 n (Guarded.embed coord old) x (D^n*B)) := by
  have p := MovingIntegral.estimate data domain hb le pay germs hd
  have prices := (restrict (MovingIntegral.raise data n) coord old).integrate (outputs G V h)
    (mul_nonneg (pow_nonneg hd n) hb) (MovingIntegral.measured domain le germs)
    (vanishes coord old live) (fun z hz => MovingIntegral.bound le pay germs hd z hz.1)
  refine ⟨p.1,p.2.1,prices.1,?_,integralPrice_finite⟩
  simp_rw [fun i => (p.2.1 i).2.2.2]
  exact prices.2.2

end
end XuGap.ObservedIntegral
#print axioms XuGap.ObservedIntegral.restrict
#print axioms XuGap.ObservedIntegral.vanishes
#print axioms XuGap.ObservedIntegral.localize
