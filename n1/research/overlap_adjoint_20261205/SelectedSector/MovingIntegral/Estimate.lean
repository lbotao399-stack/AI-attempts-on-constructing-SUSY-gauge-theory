import MovingIntegral.Weighted

/-! An actual ordered derivative of the signed integral equals the integral of the ordered derivative. Both aggregate bounds hold with the same factor, with no output count loss. -/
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

def Estimate (Q : Matrix ι ι ℝ) (β : ℂ) (V : Config m) (h : Fin n → Link m → Fin 3 → ℝ)
    (G : Out → chart → Config m → ℂ) (L : ℝ≥0∞) : Prop :=
  (∀ᶠ w in 𝓝 (0:Fin n → ℝ), ∀ i, Integrable (density Q β (G i) (ordered (slots h) V 1 w))) ∧
  (∀ i, (∀ y, regular 1 (G i y) h V) ∧ regular 1 (value Q β (G i)) h V ∧
    Integrable (jet Q β (G i) V h) ∧
    successive 1 (value Q β (G i)) h V = ∫ z, jet Q β (G i) V h z) ∧
  (∑ i, ∫⁻ z, ENNReal.ofReal ‖jet Q β (G i) V h z‖) ≤ L ∧
  ENNReal.ofReal (∑ i, ‖successive 1 (value Q β (G i)) h V‖) ≤ L ∧ L ≠ ⊤

omit [Fintype κ] in
include data domain hb price v same in
theorem near :
    ∀ᶠ w in 𝓝 (0:Fin n → ℝ), Integrable (density Q β F (ordered (slots h) V 1 w)) := by
  classical
  filter_upwards [same,integrable_near data v domain hb price] with w eq ok
  refine (ok 0 (Nat.zero_le _) 0 (fun i => Fin.elim0 i)).congr ?_
  filter_upwards with z
  by_cases hz : z ∈ chart
  · simp only [density,reading,clipped,dif_pos hz,iteratedFDeriv_zero_apply,eq]
  simp only [density,reading,clipped,dif_neg hz]

include data domain hb pay germs le in
theorem estimate (hd : 0 ≤ D) :
    Estimate Q β V h G (integralPrice β Kc Dc a R 1 n e x (D^n*B)) := by
  classical
  have single (i : Out) (y : chart) : W i y ≤ B * ∏ g, ratioPrice d x g y.val := by
    exact (Finset.single_le_sum (f:=fun i => W i y)
      (fun j _ => (germs j).choose_spec.1.pos y) (Finset.mem_univ i)).trans (pay y)
  have prices := (raise data n).integrate (outputs G V h) (mul_nonneg (pow_nonneg hd n) hb)
    (measured domain le germs)
    (fun z hz => by simp [allOutputs,outputs,clipped,hz])
    (bound le pay germs hd)
  have eq (i : Out) : regular 1 (value Q β (G i)) h V ∧
      successive 1 (value Q β (G i)) h V = ∫ z, jet Q β (G i) V h z := by
    obtain ⟨Z,v,r⟩ := germs i
    exact interchange data domain hb (single i) r v le
  refine ⟨eventually_all.mpr ?_,?_,?_,?_,integralPrice_finite⟩
  · intro i
    obtain ⟨Z,v,r⟩ := germs i
    exact near data domain hb (single i) r v
  · intro i
    obtain ⟨Z,v,r⟩ := germs i
    exact ⟨fun y => (point r v le y).1,(eq i).1,prices.2.1 i,(eq i).2⟩
  · exact prices.1
  simp_rw [fun i => (eq i).2]
  exact prices.2.2

end
end XuGap.MovingIntegral
#print axioms XuGap.MovingIntegral.Estimate
#print axioms XuGap.MovingIntegral.near
#print axioms XuGap.MovingIntegral.estimate
