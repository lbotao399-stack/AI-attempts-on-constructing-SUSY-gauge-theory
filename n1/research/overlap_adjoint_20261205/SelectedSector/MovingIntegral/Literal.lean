import MovingIntegral.Chain

/-! Transfer both the integrand jet and the iterated derivative of its integral to the original configuration. The chart cut is fixed in the pulled back coordinates. -/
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

def axes (n : ℕ) (i : Fin n) : Fin n → ℝ := Pi.single i 1

theorem unit (i : Fin n) : ‖axes n i‖ ≤ 1 := by simp [axes,Pi.norm_single]

def jet (Q : Matrix ι ι ℝ) (β : ℂ) (F : chart → Config m → ℂ) (V : Config m)
    (h : Fin n → Link m → Fin 3 → ℝ) (z : ι → ℝ) :=
  originalJoinedDensity944 Q β z *
    clipped chart (fun _ : Unit => fun y => successive 1 (F y) h V) () z

omit [DecidableEq ι] in
include v le same in
theorem point (z : chart) :
    regular 1 (F z) h V ∧ successive 1 (F z) h V = iteratedFDeriv ℝ n (Z z) 0 (axes n) := by
  apply chain (axes n) ((v.atCenter z).1.of_le (by exact_mod_cast le))
  filter_upwards [same] with y hy
  rw [flow_eq,zero_add,show ∑ i, y i • axes n i = y from expansion y]
  exact (hy z).symm

include v le same in
theorem jet_eq (Q : Matrix ι ι ℝ) (β : ℂ) :
    jet Q β F V h = reading Q β Z 0 (axes n) := by
  classical
  funext z
  by_cases hz : z ∈ chart
  · simp only [jet,reading,clipped,dif_pos hz,(point same v le ⟨z,hz⟩).2]
  simp only [jet,reading,clipped,dif_neg hz]

include v le same data domain hb price in
theorem interchange :
    regular 1 (value Q β F) h V ∧
      successive 1 (value Q β F) h V = ∫ z, jet Q β F V h z := by
  classical
  rw [jet_eq same v le]
  refine integrate (axes n) unit le ?_ (exchange data v domain hb price)
  filter_upwards [same] with y hy
  rw [flow_eq,zero_add,show ∑ i, y i • axes n i = y from expansion y]
  unfold value
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z ∈ chart
  · simp only [density,reading,clipped,dif_pos hz,iteratedFDeriv_zero_apply,hy]
  simp only [density,reading,clipped,dif_neg hz]

end
end XuGap.MovingIntegral
#print axioms XuGap.MovingIntegral.axes
#print axioms XuGap.MovingIntegral.unit
#print axioms XuGap.MovingIntegral.jet
#print axioms XuGap.MovingIntegral.point
#print axioms XuGap.MovingIntegral.jet_eq
#print axioms XuGap.MovingIntegral.interchange
