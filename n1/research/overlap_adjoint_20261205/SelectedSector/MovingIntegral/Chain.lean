import MovingIntegral.Exchange

/-! Each ordered link is differentiated on the outside of the remaining word. The inner derivative identity holds off center before taking the next derivative. -/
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

def density (Q : Matrix ι ι ℝ) (β : ℂ) (F : chart → Config m → ℂ) (Z : Config m) (z : ι → ℝ) :=
  originalJoinedDensity944 Q β z * clipped chart (fun _ : Unit => fun y => F y Z) () z

def value (Q : Matrix ι ι ℝ) (β : ℂ) (F : chart → Config m → ℂ) (Z : Config m) :=
  ∫ z, density Q β F Z z

theorem integrate (v : Fin n → E) (unit : ∀ i, ‖v i‖ ≤ 1) (le : n ≤ K)
    (eq : ∀ᶠ y : Fin n → ℝ in 𝓝 0,
      g (flow 1 h y V) = ∫ z, reading Q β f (u + ∑ i, y i • v i) (0:Fin 0 → E) z)
    (steps : ∀ᶠ w in 𝓝 u, Steps K Q β f w) :
    regular 1 g h V ∧ successive 1 g h V = ∫ z, reading Q β f u v z := by
  induction n generalizing V u with
  | zero =>
    have b := eq.self_of_nhds
    rw [Subsingleton.elim v (0 : Fin 0 → E)]
    simpa [regular,successive,flow] using b
  | succ n ih =>
    have cont : Tendsto (fun s : ℝ => u + s • v 0) (𝓝 0) (𝓝 u) := by
      have p : Continuous (fun s : ℝ => u + s • v 0) := by fun_prop
      simpa using p.tendsto 0
    have a : ∀ᶠ s in 𝓝 (0:ℝ), regular 1 g (Fin.tail h) (turn 1 (h 0) s V) ∧
        successive 1 g (Fin.tail h) (turn 1 (h 0) s V) =
          ∫ z, reading Q β f (u+s • v 0) (Fin.tail v) z := by
      filter_upwards [slices eq,cont.eventually (eventually_eventually_nhds.mpr steps)] with s hs ctrl
      refine ih (Fin.tail v) (fun i => unit i.succ) (by omega) ?_ ctrl
      filter_upwards [hs] with y hy
      rw [OrderedLinks.split,Fin.sum_univ_succ,Fin.cons_zero,← add_assoc] at hy
      simpa only [Fin.cons_succ,Fin.tail] using hy
    have b := (steps.self_of_nhds n le v unit).congr_of_eventuallyEq
      (f₁ := fun s => successive 1 g (Fin.tail h) (turn 1 (h 0) s V)) (a.mono fun _ q => q.2)
    rw [regular,successive]
    exact ⟨⟨b.differentiableAt,a.mono fun _ q => q.1⟩,b.deriv⟩

end
end XuGap.MovingIntegral
#print axioms XuGap.MovingIntegral.density
#print axioms XuGap.MovingIntegral.value
#print axioms XuGap.MovingIntegral.integrate
