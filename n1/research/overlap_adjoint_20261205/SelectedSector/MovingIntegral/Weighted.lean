import MovingIntegral.Literal

/-! The same marginal pays for the sum of absolute values over the entire output roster. Only the ratio and score bounds enter, with each distinct tail block charged once. -/
namespace XuGap.MovingIntegral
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

omit [Fintype κ] in
include data in
theorem raise (n : ℕ) : GaussianData Q C β Kc Dc a R 1 n e d x ratio (fun _ => 0) chart := by
  refine ⟨data.positive,data.realPart,data.pos,data.inverse,data.cap,data.tail,data.tilt,
    data.nn,data.price,data.rows,data.small,zero_le_one,data.event,data.ratioBound,?_⟩
  intro z _
  rw [norm_zero,scorePrice]
  positivity

def outputs (G : Out → chart → Config m → ℂ) (V : Config m) (h : Fin n → Link m → Fin 3 → ℝ)
    (i : Out) :=
  clipped chart (fun i y => successive 1 (G i y) h V) i

omit [Fintype Out] [DecidableEq ι] in
include domain le germs in
theorem measured (i : Out) : Measurable (outputs G V h i) := by
  obtain ⟨Z,v,e⟩ := germs i
  apply KernelJets.measurable_clip domain
  simp_rw [fun z => (point e v le z).2]
  exact InteriorJets.measured Z (fun z => (v.atCenter z).1) v.measured n le 0 (axes n)

omit [DecidableEq ι] in
include pay le germs in
theorem bound (hd : 0 ≤ D) (z : ι → ℝ) (hz : z ∈ chart) :
    ‖allOutputs (outputs G V h) z‖ ≤
      D^n*B * (∏ g, ratioPrice d x g z) * scorePrice 1 n z := by
  classical
  let y : chart := ⟨z,hz⟩
  have u (i : Out) : ‖outputs G V h i z‖ ≤ (D*energy z)^n * W i y := by
    obtain ⟨Z,v,e⟩ := germs i
    simp only [outputs,clipped,dif_pos hz,(point e v le ⟨z,hz⟩).2]
    exact (InteriorJets.on_unit (axes n) unit _ _).trans ((v.atCenter y).2 n le)
  rw [allOutputs_norm]
  apply (Finset.sum_le_sum (fun i _ => u i)).trans
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (pay y)
    (pow_nonneg (mul_nonneg hd (KernelJets.energy_pos _).le) n)).trans_eq ?_
  rw [mul_pow]
  dsimp only [energy,scorePrice,y]
  ring

end
end XuGap.MovingIntegral
#print axioms XuGap.MovingIntegral.raise
#print axioms XuGap.MovingIntegral.outputs
#print axioms XuGap.MovingIntegral.measured
#print axioms XuGap.MovingIntegral.bound
