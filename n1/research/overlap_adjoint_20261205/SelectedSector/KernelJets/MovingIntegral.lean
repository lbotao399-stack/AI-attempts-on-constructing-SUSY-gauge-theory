import KernelJets.MovingBound

/-! The whole product is differentiated under the original selected integral. The signed sum over the interior split is recovered at each order. -/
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
variable {γ : Type} [Fintype γ] [DecidableEq ι] [DecidableEq J]
    (old : Finset J) {β : ℂ} {Kc Dc a : ℝ} {Q C : Matrix ι ι ℝ}
    {d : γ → ι → ℝ} {x : γ → ℝ} {ρ : γ → (ι → ℝ) → ℂ}
    (data : GaussianData Q C β Kc Dc a R 1 0 (embed coord old) d x ρ (fun _ => 1) chart)
    (dom : MeasurableSet chart) (hb : 0 ≤ B)
    (price : ∀ z, W z ≤ B * ∏ i, ratioPrice d x i z.val)
    {m : ℕ} (hm : m ≤ K) (v : Fin m → E) (hv : ∀ i, ‖v i‖ ≤ 1)

omit [DecidableEq J] in
include pr lo hi hl hh loss hg hp q data dom hb price in
theorem under (p : picks g) (y : Out) {i : ℕ} (hi' : i < K)
    (dirs : Fin (i+1) → E) (unit : ∀ j, ‖dirs j‖ ≤ 1) :
    HasDerivAt (fun t : ℝ => ∫ z, reading Q β (branch coord blocked g ext F d₁ p y)
        (u + t • dirs 0) (Fin.tail dirs) z)
      (∫ z, reading Q β (branch coord blocked g ext F d₁ p y) u dirs z) 0 := by
  refine exchange data (common coord blocked g pr lo hi hl hh loss hg hp ext q p y) dom (mul_nonneg hb hp)
    (fun z => (mul_le_mul_of_nonneg_right (price z) hp).trans_eq ?_) hi' dirs unit
  ring

omit [DecidableEq J] in
include pr lo hi hl hh loss hg hp q data dom hb price hm hv in
theorem term (p : picks g) (y : Out) :
    Integrable (reading Q β (branch coord blocked g ext F d₁ p y) u v) := by
  have r := integrable_near data (common coord blocked g pr lo hi hl hh loss hg hp ext q p y) dom
    (mul_nonneg hb hp) (fun z => (mul_le_mul_of_nonneg_right (price z) hp).trans_eq (by ring))
  exact r.self_of_nhds m hm v hv

omit [DecidableEq J] in
include pr lo hi hl hh loss hg hp q data dom hb price hm hv in
theorem restore (y : Out) :
    (∑ p, ∫ z, reading Q β (branch coord blocked g ext F d₁ p y) u v z) =
      ∫ z, reading Q β (whole ext F y) u v z := by
  classical
  rw [← integral_finsetSum _ (fun p _ => term coord blocked g pr lo hi hl hh loss hg hp ext q old data dom hb price hm v hv p y)]
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z ∈ chart
  · simp only [reading,clipped,dif_pos hz,← Finset.mul_sum]
    exact congrArg (originalJoinedDensity944 Q β z * ·)
      (rejoin coord blocked g pr lo hi ext.argument u ext.smooth (whole ext F)
        (smooth_whole ext q) hm v y ⟨z,hz⟩)
  simp [reading,clipped,hz]

end
end XuGap.KernelJets
#print axioms XuGap.KernelJets.under
#print axioms XuGap.KernelJets.term
#print axioms XuGap.KernelJets.restore
