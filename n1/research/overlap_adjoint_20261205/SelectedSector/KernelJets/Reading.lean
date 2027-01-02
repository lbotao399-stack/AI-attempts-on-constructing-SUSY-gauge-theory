import KernelJets.Majorant
import KernelJets.Moving
import InteriorJets.Evaluation

/-! Contracted directional derivatives of the full integrand on a fixed chart, extended by zero off that chart. The law at the reference parameter is factored out. -/
namespace XuGap.KernelJets
noncomputable section
open scoped BigOperators

open GroupedPaths MagneticGrid Matrix Filter Topology MeasureTheory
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

def reading (Q : Matrix ι ι ℝ) (β : ℂ) (f : chart → E → ℂ)
    (w : E) {n : ℕ} (v : Fin n → E) (z : ι → ℝ) : ℂ :=
  originalJoinedDensity944 Q β z *
    clipped chart (fun _ : Unit => fun y => iteratedFDeriv ℝ n (f y) w v) () z

include domain in
omit [Fintype ι] [DecidableEq ι] in
theorem measurable_clip {Out : Type} (h : Out → chart → ℂ) (y : Out) (mh : Measurable (h y)) :
    Measurable (clipped chart h y) := by
  classical
  exact mh.dite (measurable_const) domain

include p domain in
theorem measured_reading (Q : Matrix ι ι ℝ) (β : ℂ) (w : E)
    {n : ℕ} (hn : n ≤ K) (v : Fin n → E) : Measurable (reading Q β f w v) :=
  (density_measured Q β).mul (measurable_clip domain _ ()
    (InteriorJets.measured f (fun z => (p.atCenter z).1) p.measured n hn w v))

include p in
theorem line_reading (Q : Matrix ι ι ℝ) (β : ℂ)
    {n : ℕ} (hn : n < K) (v : Fin (n+1) → E) (z : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => reading Q β f (u + s • v 0) (Fin.tail v) z)
      (reading Q β f (u + t • v 0) v z) t := by
  classical
  by_cases hz : z ∈ chart
  · simp only [reading,clipped,dif_pos hz]
    exact (InteriorJets.line u v (f ⟨z,hz⟩) (p.atCenter _).1 hn t).const_mul _
  · simp only [reading,clipped,dif_neg hz,mul_zero]
    exact hasDerivAt_const _ _

end
end XuGap.KernelJets
#print axioms XuGap.KernelJets.reading
#print axioms XuGap.KernelJets.measurable_clip
#print axioms XuGap.KernelJets.measured_reading
#print axioms XuGap.KernelJets.line_reading
