import SectorGap.Prices

/-!
# Pointwise first and second moments under disintegration

The double has reversed order on the reflected pair. The star is
transported by the reconstruction on the original label space.
-/

noncomputable section
open scoped Topology
open Filter MeasureTheory GoT LatticeGap LatticeDag.FieldNodes

namespace SectorGap.Point

variable {S : Schwinger} {G : Points} {o : Ops} {M : Mixture}
variable {D : Decomposition M.T} {Y : D.Λ → Family M.T.L}

def read (M : Mixture) (Z : Family M.T.L) (V : Fin 6 → Label) (i : Index) (r s : ℝ) :=
  coefficient i r s * Z 2 (M.read ∘ pair V i) (euclid (locations i r s))

def normTest (M : Mixture) (Z : Family M.T.L) (o : Ops) (V : Fin 6 → Label) (i : Index)
    (r s : ℝ) (t : ℕ) :=
  ‖coefficient i r s‖^2 *
    (Z 4 (M.read ∘ twice o.star (pair V i)) (euclid (doubled i r s t))).re

theorem adjoints (B : Built S G o M) (V : Fin 2 → Label) :
    M.read ∘ twice o.star V = twice M.T.star (M.read ∘ V) := by
  funext j
  induction j using Fin.addCases (m := 2) (n := 2) <;>
    simp only [twice, Function.comp_apply, Fin.append_left, Fin.append_right, B.star]

theorem bounds (B : Built S G o M) (F : Sector M.T) (op : Operators F.theory)
    (Z : Family M.T.L) (hZ : ∀ k V, Continues F.theory V (Z k V))
    (V : Fin 6 → Label) (i : Index) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (t : ℕ) :
    ‖read M Z V i r s‖ ^ 2 ≤ normTest M Z o V i r s t := by
  rw [read,normTest,norm_mul,mul_pow,adjoints B]
  exact mul_le_mul_of_nonneg_left
    (square op Z hZ _ (later_time hr hs i.1) (time_pos hr hs i.1 t)) (sq_nonneg _)

theorem mixed (B : Built S G o M) (ops : Operators M.T) (hD : Decomposes D)
    (hY : ∀ᵐ a ∂D.μ, ∀ k V, Continues (D.F a).theory V (Y a k V))
    {n : ℕ} (V : Fin (n + 1) → Label) (x : Fin (n + 1) → E4)
    (lt : ∀ i j, i < j → x i 0 < x j 0) :
    Integrable (fun a => Y a _ (M.read ∘ V) (euclid x)) D.μ ∧
    (∫ a, Y a _ (M.read ∘ V) (euclid x) ∂D.μ) = G _ x V := by
  obtain ⟨hi,e⟩ := average_at (G := fun a => Y a _ (M.read ∘ V)) ops hD
    (B.continues _ V) (hY.mono fun a ha => ha _ _) (Recon.euclid_mem' lt)
  exact ⟨hi, e.trans (B.value _ V x lt)⟩

theorem read_mean (B : Built S G o M) (ops : Operators M.T) (hD : Decomposes D)
    (hY : ∀ᵐ a ∂D.μ, ∀ k V, Continues (D.F a).theory V (Y a k V))
    (V : Fin 6 → Label) (i : Index) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    Integrable (fun a => read M (Y a) V i r s) D.μ ∧
    (∫ a, read M (Y a) V i r s ∂D.μ) = first (Profiles.evaluate G) V i r s := by
  obtain ⟨h,e⟩ := mixed B ops hD hY (pair V i) (locations i r s)
    (axis_order (later_time hr hs i.1))
  exact ⟨h.const_mul _, by unfold read first Profiles.evaluate; rw [integral_const_mul,e]⟩

theorem reflected_mean (B : Built S G o M) (ops : Operators M.T) (hD : Decomposes D)
    (hY : ∀ᵐ a ∂D.μ, ∀ k V, Continues (D.F a).theory V (Y a k V))
    (V : Fin 6 → Label) (i : Index) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (t : ℕ) :
    Integrable (fun a => normTest M (Y a) o V i r s t) D.μ ∧
    (∫ a, normTest M (Y a) o V i r s t ∂D.μ) =
      second (Profiles.evaluate G) o.star V i r s t := by
  obtain ⟨h,e⟩ := mixed B ops hD hY (twice o.star (pair V i)) (doubled i r s t)
    (mirror_order (later_time hr hs i.1)
      (time_pos hr hs i.1 t))
  refine ⟨h.re.const_mul _, ?_⟩
  unfold normTest second
  rw [integral_const_mul]
  have eq := integral_re (𝕜 := ℂ) h
  rw [e] at eq
  exact congrArg (fun a => ‖coefficient i r s‖ ^ 2 * a) eq

theorem Tests.reflect (w : Tests (Profiles.evaluate G) o.star) (B : Built S G o M) (ops : Operators M.T) (hD : Decomposes D)
    (hY : ∀ᵐ a ∂D.μ, ∀ k V, Continues (D.F a).theory V (Y a k V)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧
    ∀ᵐ a ∂D.μ, ∀ i, Tendsto (fun j => read M (Y a) w.V i (w.r (ns j)) (w.s (ns j)))
      atTop (𝓝 (target w.L i)) := by
  haveI := D.prob
  refine aggregate (cost := fun q => term (Profiles.evaluate G) o.star w.V w.L (w.r q) (w.s q) (w.t q))
    (Y := fun i q a => read M (Y a) w.V i (w.r q) (w.s q)) (c := target w.L) w.bound ?_
  intro i q
  have f := read_mean B ops hD hY w.V i (w.small_r q).1 (w.small_s q).1
  have g := reflected_mean B ops hD hY w.V i (w.small_r q).1 (w.small_s q).1 (w.t q)
  have bound : ∀ᵐ x ∂D.μ, ‖read M (Y x) w.V i (w.r q) (w.s q)‖ ^ 2 ≤
      normTest M (Y x) o w.V i (w.r q) (w.s q) (w.t q) := by
    filter_upwards [hD.operators,hY] with x hx hy
    exact bounds B (D.F x) hx (Y x) hy w.V i (w.small_r q).1 (w.small_s q).1 _
  have le := loss (target w.L i) f.1 g.1 bound
  rw [f.2, g.2] at le
  exact le

end SectorGap.Point

#print axioms SectorGap.Point.bounds
#print axioms SectorGap.Point.mixed
#print axioms SectorGap.Point.read_mean
#print axioms SectorGap.Point.reflected_mean
#print axioms SectorGap.Point.Tests.reflect
