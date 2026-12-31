import KernelJets.Partial

/-! Differentiate at every point of the common neighbourhood using one majorant. This is the off-centre derivative needed for the signed series. -/
namespace XuGap.KernelJets
noncomputable section
open scoped BigOperators

open WickJets Matrix
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℕ} {u : E} {D B : ℝ}
open Filter Topology MeasureTheory MagneticGrid
open scoped ENNReal
variable {ι : Type} [Fintype ι] {chart : Set (ι → ℝ)}
open Guarded InteriorJets GroupedPaths
variable {T J χ Seed Out : Type} [Fintype χ] [Fintype Out]
    (coord : J × χ ↪ ι) (blocked : Seed → Finset T) {n : ℕ} (g : Fin n → Record T J)
    {R d₁ L H G P : ℝ} (pr : 0 < R) (lo : 1 < d₁) (hi : d₁ < 2)
    (hl : 0 ≤ L) (hh : 1 ≤ H) (loss : controls χ K d₁ H) (hg : 0 ≤ G) (hp : 0 ≤ P)
    {target : Out → chart → ℂ} (ext : Extension K u R L G P target)
    {W : chart → ℝ} {F : chart → E → ℂ} (q : Variation K u D W F)
variable {γ : Type} [Fintype γ] [DecidableEq ι]
    (old : Finset J) {β : ℂ} {Kc Dc a : ℝ} {Q C : Matrix ι ι ℝ}
    {d : γ → ι → ℝ} {x : γ → ℝ} {ρ : γ → (ι → ℝ) → ℂ}
    (data : GaussianData Q C β Kc Dc a R 1 0 (embed coord old) d x ρ (fun _ => 1) chart)
    (dom : MeasurableSet chart)
    {m : ℕ} (hm : m ≤ K) (v : Fin m → E) (hv : ∀ i, ‖v i‖ ≤ 1)
variable {A b₀ : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ b₀) {w : E}
    (bounds : ∀ᶠ b in 𝓝 w, ext.valid b ∧ ∀ z, priced K b (A*energy z.val)
      (b₀ * (∏ i, ratioPrice d x i z.val) * Real.exp (1/(16*Kc)*energy z.val)) (F z))

include pr lo hi hl hh loss hg hp q data dom ha hb bounds in
theorem local_exchange (p : picks g) (y : Out) {l : ℕ} (order : l < K)
    (dirs : Fin (l+1) → E) (unit : ∀ j, ‖dirs j‖ ≤ 1) :
    HasDerivAt (fun t : ℝ => ∫ z, reading Q β (branch coord blocked g ext F d₁ p y)
        (w + t • dirs 0) (Fin.tail dirs) z)
      (∫ z, reading Q β (branch coord blocked g ext F d₁ p y) w dirs z) 0 := by
  let f := branch coord blocked g ext F d₁ p y
  let a := fun t : ℝ => w + t • dirs 0
  have w0 : a 0 = w := by simp [a]
  have hw : Tendsto a (𝓝 0) (𝓝 w) := by
    have h : Continuous a := by unfold a; fun_prop
    exact w0 ▸ h.continuousAt (x := 0)
  let B := b₀ * ((4*(H*L)*(∑ i, ((g i).guards.length:ℝ))+(A+G))^(l+1) * P)
  let s := {t : ℝ | ∀ z, ‖reading Q β f (a t) dirs z‖ ≤ major Q β Kc d x K z * B}
  have hs : s ∈ 𝓝 0 := hw.eventually (bounds.mono fun _ h =>
    single_away coord blocked g pr lo hi hl hh loss hg hp ext q old data order dirs unit ha hb h.1 h.2 p y)
  have h₀ : Integrable (reading Q β f (a 0) (Fin.tail dirs)) := by
    rw [w0]
    have h := bounds.self_of_nhds
    exact single_integrable coord blocked g pr lo hi hl hh loss hg hp ext q old data dom order.le _ (fun i => unit i.succ)
      ha hb h.1 h.2 p y
  have c := common coord blocked g pr lo hi hl hh loss hg hp ext q p y
  have line (z : ι → ℝ) (t : ℝ) :
      HasDerivAt (fun b => reading Q β f (a b) (Fin.tail dirs) z)
        (reading Q β f (a t) dirs z) t := by
    classical
    by_cases hz : z ∈ chart
    · simp only [reading,GroupedPaths.clipped,dif_pos hz]
      exact (InteriorJets.line w dirs (f ⟨z,hz⟩) (c.atCenter _).1 order t).const_mul _
    simp only [reading,GroupedPaths.clipped,dif_neg hz,mul_zero]
    exact hasDerivAt_const _ _
  have step := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t => reading Q β f (a t) (Fin.tail dirs))
    (F' := fun t => reading Q β f (a t) dirs) hs
    (Eventually.of_forall fun t =>
      (measured_reading c dom Q β (a t) order.le (Fin.tail dirs)).aestronglyMeasurable) h₀
    (measured_reading c dom Q β (a 0) order dirs).aestronglyMeasurable
    (bound := fun z => major Q β Kc d x K z * B)
    (Eventually.of_forall fun z _ ht => ht z)
    ((major_integrable data K).mul_const B)
    (Eventually.of_forall fun z t _ => line z t)
  simpa only [w0,a,f] using step.2

end
end XuGap.KernelJets
#print axioms XuGap.KernelJets.local_exchange
