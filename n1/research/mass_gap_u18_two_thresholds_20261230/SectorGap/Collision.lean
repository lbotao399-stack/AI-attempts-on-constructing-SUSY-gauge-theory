import SectorGap.Transfer

/-!
# A collision test using at most four insertions

U is a word of length two and V a word of length one. Compare the three
entries of their reflected Gram matrix. When U approaches V in the
averaged squared norm, and V has a nonzero limiting squared norm in the
sectors, the Wick prediction for U cannot tend to zero there.

The comparison only costs one first moment of each Gram entry. All the
rows requiring second moments now have length two.
-/

noncomputable section

open scoped Topology
open Filter MeasureTheory GoT LatticeGap

namespace SectorGap

/-- The entries are U*U, V*U, V*V. Only real coefficients are needed. -/
def Gram (a b c : ℂ) : Prop :=
  ∀ x y : ℝ, 0 ≤ x^2 * a.re + 2*x*y * b.re + y^2 * c.re

def cost (a b c : ℂ) := a.re - 2*b.re + c.re

theorem Gram.bounds {a b c : ℂ} (h : Gram a b c) :
    0 ≤ cost a b c ∧ c.re ≤ 2 * cost a b c + 2 * a.re := by
  unfold cost
  constructor
  · linarith [h 1 (-1)]
  · linarith [h 2 (-1)]

/-- One ordered configuration, including the three Gram entries. -/
structure Collision where
  shape : Sample
  mixed : Row
  ref : Row
  three : mixed.k + 1 = 3
  two : ref.k + 1 = 2

namespace Collision

variable (d : Collision)

/-- Replace the length-four slot by the reference norm. Keep all six pairs. -/
def pair (i : Fin 7) : Row := if i = 0 then d.ref else d.shape.row i

theorem arity (i : Fin 7) : (d.pair i).k + 1 = 2 := by
  by_cases h : i = 0
  · simpa only [pair, if_pos h] using d.two
  · simp only [pair, if_neg h, Sample.fields]

def price (S : Schwinger) :=
  cost ((d.shape.row 0).source S) (d.mixed.source S) (d.ref.source S)

def normDiff (M : Mixture) (G : Family M.T.L) :=
  cost ((d.shape.row 0).eval M G) (d.mixed.eval M G) (d.ref.eval M G)

/-- This is the finite-row reflection inequality. No scaling limit in
a sector is a premise. -/
def Positive (M : Mixture) : Prop :=
  ∀ (F : Sector M.T), Wightman F.theory →
    ∀ G : Family M.T.L, (∀ k V, Continues F.theory V (G k V)) →
      Gram ((d.shape.row 0).eval M G) (d.mixed.eval M G) (d.ref.eval M G)

variable {M : Mixture} {S : Schwinger} {D : Decomposition M.T} {G : D.Λ → Family M.T.L}

theorem average (pos : d.Positive M)
    (laws : ∀ᵐ a ∂D.μ, Wightman (D.F a).theory ∧
      ∀ k V, Continues (D.F a).theory V (G a k V))
    (avg : ∀ r : Row, Integrable (fun a => r.eval M (G a)) D.μ ∧
      (∫ a, r.eval M (G a) ∂D.μ) = r.source S) :
    Integrable (fun a => |d.normDiff M (G a)|) D.μ ∧
      (∫ a, |d.normDiff M (G a)| ∂D.μ) = d.price S := by
  have re (r : Row) : (∫ a, (r.eval M (G a)).re ∂D.μ) = (r.source S).re := by
    exact (integral_re (𝕜 := ℂ) (avg r).1).trans (congrArg Complex.re (avg r).2)
  have hi (r : Row) : Integrable (fun a => (r.eval M (G a)).re) D.μ :=
    (avg r).1.re
  have ha := hi (d.shape.row 0)
  have hb := hi d.mixed
  have hc := hi d.ref
  constructor
  · exact ((ha.sub (hb.const_mul 2)).add hc).abs
  rw [integral_congr_ae (g := fun a => d.normDiff M (G a))
    (laws.mono fun a h => abs_of_nonneg (pos (D.F a) h.1 (G a) h.2).bounds.1)]
  unfold normDiff price cost
  have hab : Integrable (fun a => ((d.shape.row 0).eval M (G a)).re -
      2 * (d.mixed.eval M (G a)).re) D.μ := ha.sub (hb.const_mul 2)
  rw [integral_add hab hc, integral_sub ha (hb.const_mul 2),
    integral_const_mul, re, re, re]

/-- In a Gaussian sector the squared norm of V is bounded by twice the
comparison cost plus twice the real part of the three Wick products. -/
theorem bound (dim : M.T.dim 6 = (Label.dim 6).map M.read)
    (pos : d.Positive M) (F : Sector M.T) (w : Wightman F.theory)
    (G : Family M.T.L) (ct : ∀ k V, Continues F.theory V (G k V))
    (ga : GaussFour F.theory) :
    let y := fun i => (d.pair i).eval M G
    (y 0).re ≤ 2 * |d.normDiff M G| +
      2 * (y 1 * y 2 + y 3 * y 4 + y 5 * y 6).re := by
  have zero : defect (fun i => (d.shape.row i).eval M G) = 0 := by
    rw [d.shape.evaluate]
    refine gauss_euclid w ga ct (fun i => ?_) d.shape.spatial d.shape.order
    change M.read (d.shape.V i) ∈ M.T.dim 6
    rw [dim]
    exact Submodule.mem_map_of_mem (d.shape.dim i)
  have eq := sub_eq_zero.mp zero
  have b := (pos F w G ct).bounds
  dsimp only
  rw [abs_of_nonneg (show 0 ≤ d.normDiff M G from b.1)]
  simp only [pair, if_true, if_neg (show (1 : Fin 7) ≠ 0 by decide),
    if_neg (show (2 : Fin 7) ≠ 0 by decide), if_neg (show (3 : Fin 7) ≠ 0 by decide),
    if_neg (show (4 : Fin 7) ≠ 0 by decide), if_neg (show (5 : Fin 7) ≠ 0 by decide),
    if_neg (show (6 : Fin 7) ≠ 0 by decide)]
  unfold normDiff
  rw [← eq]
  exact b.2

end Collision

/-- j is the index of the collision distance and q is the index of the
overall scale. Limits at fixed j concern the mixture only. -/
structure CollisionTests (M : Mixture) (S : Schwinger) where
  trial : ℕ → ℕ → Collision
  c : ℕ → Fin 7 → ℂ
  z : Fin 7 → ℂ
  visible : 0 < (z 0).re
  small : ∀ i, i ≠ 0 → z i = 0
  limit : ∀ i, Tendsto (fun j => c j i) atTop (𝓝 (z i))
  first : ∀ j i, Tendsto (fun q => ((trial j q).pair i).source S) atTop (𝓝 (c j i))
  control : ∀ j i, Control M S (fun q => (trial j q).pair i) (c j i)
  positive : ∀ j q, (trial j q).Positive M
  r : ℕ → ℝ
  compare : ∀ j, Tendsto (fun q => (trial j q).price S) atTop (𝓝 (r j))
  vanish : Tendsto r atTop (𝓝 0)

theorem CollisionTests.length {M : Mixture} {S : Schwinger} (d : CollisionTests M S)
    (j q : ℕ) (i : Fin 7) (t : ℕ) :
    ((d.trial j q).shape.row 0).k + 1 = 4 ∧ ((d.trial j q).mixed.k + 1 = 3) ∧
      ((d.trial j q).pair i).k + 1 = 2 ∧ ((d.control j i).row q t).k + 1 = 4 := by
  have two := (d.trial j q).arity i
  refine ⟨by simp only [Sample.fields, if_true], (d.trial j q).three, two, ?_⟩
  rw [(d.control j i).size, two]

theorem CollisionTests.exclude {M : Mixture} {S : Schwinger} (d : CollisionTests M S)
    (dim : M.T.dim 6 = (Label.dim 6).map M.read)
    (D : Decomposition M.T) (G : D.Λ → Family M.T.L)
    (laws : ∀ᵐ a ∂D.μ, Wightman (D.F a).theory ∧
      ∀ k V, Continues (D.F a).theory V (G a k V))
    (avg : ∀ r : Row, Integrable (fun a => r.eval M (G a)) D.μ ∧
      (∫ a, r.eval M (G a) ∂D.μ) = r.source S) :
    ∀ᵐ a ∂D.μ, ¬ GaussFour (D.F a).theory := by
  haveI := D.prob
  let Y (j : ℕ) (i : Fin 7) (q : ℕ) (a : D.Λ) := ((d.trial j q).pair i).eval M (G a)
  let W (j q : ℕ) (a : D.Λ) := |(d.trial j q).normDiff M (G a)|
  have h j i : ReflectionEstimate D.μ (Y j i) (d.c j i) :=
    (d.control j i).estimate (d.first j i) D G laws avg
  have a j q := (d.trial j q).average (d.positive j q) laws avg
  have lim j : Tendsto (fun q => ∫ l, W j q l ∂D.μ) atTop (𝓝 (d.r j)) :=
    (d.compare j).congr fun q => (a j q).2.symm
  obtain ⟨n, p, _, _, each⟩ := diagonal_with h d.limit (W := W)
    (fun _ _ _ => abs_nonneg _) (fun j q => (a j q).1) lim d.vanish
  filter_upwards [laws, each] with l ⟨hl, hc⟩ ⟨hw, hy⟩
  intro ga
  have p0 : Tendsto (fun k => Y (n k) 1 (p k) l * Y (n k) 2 (p k) l +
      Y (n k) 3 (p k) l * Y (n k) 4 (p k) l +
      Y (n k) 5 (p k) l * Y (n k) 6 (p k) l) atTop (𝓝 0) := by
    have h0 := (((hy 1).mul (hy 2)).add ((hy 3).mul (hy 4))).add ((hy 5).mul (hy 6))
    simpa only [d.small 1 (by decide), d.small 3 (by decide), d.small 5 (by decide),
      zero_mul, add_zero] using h0
  have ref := (Complex.continuous_re.tendsto _).comp (hy 0)
  have price := (hw.const_mul 2).add (((Complex.continuous_re.tendsto _).comp p0).const_mul 2)
  have le := le_of_tendsto_of_tendsto' ref price fun k =>
    (d.trial (n k) (p k)).bound dim (d.positive _ _) (D.F l) hl (G l) hc ga
  apply d.visible.not_le
  simpa only [Complex.zero_re, mul_zero, add_zero] using le

def CollisionWords (P : Programme) : Prop :=
  ∀ s, EnergyZero (P.limit s).T → Nonempty (CollisionTests (P.limit s) s.S)

theorem collisionSectors (P : Programme) (c4 : SectorContinuation) (tie : P.Tie)
    (fields : P.FieldOperators) (loc : P.GradedLocality) (lor : P.LorentzRestored)
    (susy : P.Supercharges) (stress : P.StressTranslates) (words : CollisionWords P) :
    P.CumulantSectors := by
  intro s e D hD
  obtain ⟨G, laws, avg⟩ := averages P c4 tie fields loc lor susy stress s e D hD
  obtain ⟨d⟩ := words s e
  exact d.exclude (tie.dim s 6) D G laws avg

end SectorGap

#print axioms SectorGap.Gram.bounds
#print axioms SectorGap.Collision.average
#print axioms SectorGap.CollisionTests.length
#print axioms SectorGap.CollisionTests.exclude
#print axioms SectorGap.collisionSectors
