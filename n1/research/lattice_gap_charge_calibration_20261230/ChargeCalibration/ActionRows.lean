import ChargeCalibration.LatticeEnergy
import ChargeCalibration.DivideSpeed

namespace ChargeCalibration
open Filter Topology LatticeGap LatticeDag.Energy

/-- Real readings of the trace expansion at one cutoff. The scalar is
common before evaluation in the two functionals. -/
structure ActionRows where
  x : ℝ
  θA : ℝ
  θP : ℝ
  scalar : ℝ
  errA : ℝ
  errP : ℝ

noncomputable def rat (tr : Trajectory) (i N : ℕ) :=
  ratio (tr.size i N) (tr.β i N)

noncomputable def markA (tr : Trajectory) (i N : ℕ) :=
  plainInsertion (tr.size i N) (tr.β i N) / plainValue (tr.size i N) (tr.β i N)

noncomputable def markP (tr : Trajectory) (i N : ℕ) :=
  twistedInsertion (tr.size i N) (tr.β i N) / plainValue (tr.size i N) (tr.β i N)

structure Decomposition (fam : CouplingFamily) (δ : ℝ) (i N : ℕ) (w : ActionRows) : Prop where
  A : -speed fam δ i N * markA (fam.tr δ) i N = w.x * w.θA + w.scalar + w.errA
  P : -speed fam δ i N * markP (fam.tr δ) i N =
    w.x * w.θP + rat (fam.tr δ) i N * w.scalar + w.errP

variable {fam : CouplingFamily} {δ : ℝ} {i N : ℕ}

theorem cancel_scalar {w : ActionRows} (h : Decomposition fam δ i N w) :
    -speed fam δ i N * sample (fam.tr δ) i N =
      w.x * (w.θP - rat (fam.tr δ) i N * w.θA) +
      (w.errP - rat (fam.tr δ) i N * w.errA) := by
  change -speed fam δ i N * (markP (fam.tr δ) i N - rat (fam.tr δ) i N * markA (fam.tr δ) i N) = _
  linear_combination h.P - rat (fam.tr δ) i N * h.A

noncomputable def slopeFactor : ℝ := Real.pi ^ 2 / 3

/-- The microscopic trace input along one refinement. These are claims
about the two bare insertions and stress readings, without energy in
the hypotheses or a limit of the bare speeds. -/
structure TraceInput (fam : CouplingFamily) (δ : ℝ) (i : ℕ) (k : ℕ → ℕ) (Δ : ℝ) where
  rows : ℕ → ActionRows
  decomposition : ∀ᶠ l in atTop, Decomposition fam δ i (k l) (rows l)
  matching : Tendsto (fun l => (rows l).x + slopeFactor * speed fam δ i (k l)) atTop (𝓝 0)
  negligibleA : Tendsto (fun l => (rows l).errA) atTop (𝓝 0)
  negligibleP : Tendsto (fun l => (rows l).errP) atTop (𝓝 0)
  stress : Tendsto (fun l => (rows l).θP - rat (fam.tr δ) i (k l) * (rows l).θA)
    atTop (𝓝 Δ)

theorem sample_limit {S : Disk fam} {k : ℕ → ℕ} {Δ r : ℝ}
    (hv : CouplingRate S) (hδ : δ ∈ Set.Ioo fam.lo fam.hi)
    (hr : Tendsto (fun l => rat (fam.tr δ) i (k l)) atTop (𝓝 r))
    (h : TraceInput fam δ i k Δ) :
    Tendsto (fun l => sample (fam.tr δ) i (k l)) atTop (𝓝 (slopeFactor * Δ)) := by
  obtain ⟨b, hb, hspeed⟩ := speed_floor hv
  have he := h.negligibleP.sub (hr.mul h.negligibleA)
  rw [mul_zero, sub_zero] at he
  exact trace_limit hb (fun l => hspeed δ hδ i (k l)) h.matching h.stress he
    (h.decomposition.mono fun _ hl => cancel_scalar hl)

end ChargeCalibration

#print axioms ChargeCalibration.cancel_scalar
#print axioms ChargeCalibration.sample_limit
