import SectorGap.Transfer

/-!
# From a countable list of ordered pairs to the four pointwise matrices

A quantitative interior estimate can be used before choosing sectors.
Only the raw mixture tests and their reflected doubles have prescribed
limits. The two errors in the estimate may depend on the sector.
-/

noncomputable section

open scoped Topology
open Filter MeasureTheory GoT LatticeGap

namespace SectorGap

abbrev Six := Matrix (Fin 6) (Fin 6) ℂ
abbrev TwoKernels := Fin 6 → Fin 6 → TubeFun 2
abbrev Index := Fin 4 × Fin 6 × Fin 6
/-- Ordinary pairs and twelve reflected two-point controls, six at
each of the two scales. -/
abbrev Probe := Index ⊕ Fin 12

def values (L : Six) : Fin 4 → Six := ![(1 / 64 : ℂ) • L, L, L, L]

def normalized (H : TwoKernels) (d x y : ℝ) : Six :=
  let G : Six := Matrix.of fun i j => H i j (euclid ![timePoint x, timePoint y])
  (d : ℂ) ^ 6 • (logFactor d * G * logFactor d)

def readings (H : TwoKernels) (r s : ℝ) : Fin 4 → Six :=
  ![normalized H r 0 (2*r), normalized H r r (2*r),
    normalized H r 0 (r+s), normalized H s r (r+s)]

def anchor (z : Probe → ℂ) : ℝ := 1 + ∑ i : Fin 12, ‖z (.inr i)‖

/-- A point evaluation differs from a smeared one by a modulus times
the size of the positive controls. Compare the argument after (9) of
OA Sector Wick. No limit of a point function is a hypothesis here. -/
def Interior (M : Mixture) (V : Fin 6 → Label) (r s : ℕ → ℝ)
    (w : ℕ → Probe → ℕ → Row) : Prop :=
  ∀ (F : Sector M.T), Wightman F.theory →
    ∀ G : Family M.T.L, (∀ k V, Continues F.theory V (G k V)) →
      ∃ (H : TwoKernels) (δ ε : ℕ → ℝ),
        (∀ i j, Connected F.theory (M.read (V i)) (M.read (V j)) (H i j)) ∧
        Tendsto δ atTop (𝓝 0) ∧ Tendsto ε atTop (𝓝 0) ∧
        ∀ j q k a b,
          ‖readings H (r q) (s q) k a b - (w j (.inl (k,a,b)) q).eval M G‖ ≤
            (δ j + ε q) * anchor (fun i => (w j i q).eval M G)

/-- All paired probes are tested by the same ordered mixture limits as
the cumulant. The limiting matrix need only meet the two algebraic tests
in LogRunning. -/
structure Running (M : Mixture) (S : Schwinger) where
  V : Fin 6 → Label
  dim : ∀ i, V i ∈ Label.dim 6
  r : ℕ → ℝ
  s : ℕ → ℝ
  small_r : ∀ n, 0 < r n ∧ r n < 1
  small_s : ∀ n, 0 < s n ∧ s n < 1
  shrink : Tendsto r atTop (𝓝 0)
  ratio : Tendsto (fun n => Real.log (1 / r n) / Real.log (1 / s n)) atTop (𝓝 (1 / 2))
  L : Six
  det : L.det ≠ 0
  block : ∀ b, twoFour b * L = L * twoFour b
  w : ℕ → Probe → ℕ → Row
  arity : ∀ j i q, (w j i q).k = 1
  c : ℕ → Probe → ℂ
  z : Probe → ℂ
  point : ∀ k a b, z (.inl (k,a,b)) = values L k a b
  mollify : ∀ i, Tendsto (fun j => c j i) atTop (𝓝 (z i))
  first : ∀ j i, Tendsto (fun q => (w j i q).source S) atTop (𝓝 (c j i))
  control : ∀ j i, Control M S (w j i) (c j i)
  interior : Interior M V r s w

theorem read_limit {R : ℕ → Fin 4 → Six} {Y : ℕ → Probe → ℂ} {z : Probe → ℂ}
    {L : Six} (point : ∀ k a b, z (.inl (k,a,b)) = values L k a b)
    (t : ∀ i, Tendsto (fun n => Y n i) atTop (𝓝 (z i)))
    {e : ℕ → ℝ} (te : Tendsto e atTop (𝓝 0))
    (err : ∀ n k a b, ‖R n k a b - Y n (.inl (k,a,b))‖ ≤ e n * anchor (Y n)) :
    ∀ k, Tendsto (fun n => R n k) atTop (𝓝 (values L k)) := by
  have ha : Tendsto (fun n => anchor (Y n)) atTop (𝓝 (anchor z)) :=
    tendsto_const_nhds.add (tendsto_finset_sum Finset.univ (fun i _ => (t (.inr i)).norm))
  have he : Tendsto (fun n => e n * anchor (Y n)) atTop (𝓝 0) := by
    simpa only [zero_mul] using te.mul ha
  intro k
  refine tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => ?_
  have h : Tendsto (fun n => R n k a b - Y n (.inl (k,a,b))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
      (fun _ => norm_nonneg _) (fun n => err n k a b)
  have l := h.add (t (.inl (k,a,b)))
  simp only [sub_add_cancel, zero_add, point] at l
  exact l

/-- Fix the scales and widths before taking the conull set. -/
theorem Running.transfer {M : Mixture} {S : Schwinger} (d : Running M S)
    (dim : M.T.dim 6 = (Label.dim 6).map M.read)
    (D : Decomposition M.T) (G : D.Λ → Family M.T.L)
    (laws : ∀ᵐ a ∂D.μ, Wightman (D.F a).theory ∧
      ∀ k V, Continues (D.F a).theory V (G a k V))
    (avg : ∀ r : Row, Integrable (fun a => r.eval M (G a)) D.μ ∧
      (∫ a, r.eval M (G a) ∂D.μ) = r.source S) :
    ∀ᵐ a ∂D.μ, LogRunning (D.F a).theory := by
  haveI := D.prob
  let Y (j : ℕ) (i : Probe) (q : ℕ) (a : D.Λ) := (d.w j i q).eval M (G a)
  have h (j i) : ReflectionEstimate D.μ (Y j i) (d.c j i) :=
    (d.control j i).estimate (d.first j i) D G laws avg
  obtain ⟨n, q, hn, hq, good⟩ := diagonal h d.mollify
  filter_upwards [laws, good] with a ha t
  obtain ⟨H, δ, ε, hc, hδ, hε, eq⟩ := d.interior _ ha.1 _ ha.2
  have err : Tendsto (fun j => δ (n j) + ε (q j)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, add_zero] using
      (hδ.comp hn.tendsto_atTop).add (hε.comp hq.tendsto_atTop)
  have l := read_limit (R := fun j => readings H (d.r (q j)) (d.s (q j)))
    (Y := fun j i => Y (n j) i (q j) a) d.point t err (fun j => eq (n j) (q j))
  refine ⟨M.read ∘ d.V, H, d.r ∘ q, d.s ∘ q, d.L, ?_, hc, fun j => d.small_r _,
    fun j => d.small_s _, d.shrink.comp hq.tendsto_atTop, d.ratio.comp hq.tendsto_atTop,
    d.det, d.block, l 0, l 1, l 2, l 3⟩
  intro i
  change M.read (d.V i) ∈ M.T.dim 6
  rw [dim]
  exact Submodule.mem_map_of_mem (d.dim i)

def RunningTests (P : Programme) : Prop :=
  ∀ s, EnergyZero (P.limit s).T → Nonempty (Running (P.limit s) s.S)

theorem runningSectors (P : Programme) (c4 : SectorContinuation) (tie : P.Tie)
    (fields : P.FieldOperators) (loc : P.GradedLocality) (lor : P.LorentzRestored)
    (susy : P.Supercharges) (stress : P.StressTranslates) (words : RunningTests P) :
    P.RunningSectors := by
  intro s e D hD
  obtain ⟨d⟩ := words s e
  obtain ⟨G, laws, avg⟩ := averages P c4 tie fields loc lor susy stress s e D hD
  exact d.transfer (tie.dim s 6) D G laws avg

end SectorGap

#print axioms SectorGap.read_limit
#print axioms SectorGap.Running.transfer
#print axioms SectorGap.runningSectors
