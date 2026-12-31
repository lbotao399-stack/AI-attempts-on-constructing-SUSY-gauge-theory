import ChargeLimit.Measurements

/-! An unseparated test on the signed lattice limits. The common
coefficient requirement and the optional normal-family hypotheses
are explicit. The target still requires convergence at *all* orders. -/
noncomputable section
open Paper MeasureTheory Filter
open scoped Topology SchwartzMap Matrix.Norms.L2Operator
namespace ChargeLimit.Ordered
open Physical

structure Regulators where
  c : SU2 → ℝ
  N : ℕ → ℕ+
  a : ℕ → ℝ
  β : ℕ → ℝ
  Z : ℕ → Matrix Paper.Field Paper.Field ℂ

namespace Regulators
variable (L : Regulators) {S : Type} [MeasurableSpace S] {P : Measure S} {T : S → QuantumTheory}

def table : Data where
  get l f := limUnder atTop fun n =>
    latticeCorrelation (N:=L.N n) (L.a n) (L.β n) L.c (L.Z n) l f

structure Realizes (P : Measure S) (T : S → QuantumTheory) : Prop where
  cutoff : IsCutoff L.c
  positive : ∀ n, 0 < L.a n
  spacing : Tendsto L.a atTop (𝓝 0)
  period : Tendsto (fun n => (L.N n : ℝ) * L.a n) atTop atTop
  coupling : Tendsto L.β atTop atTop
  parity : ∀ n l m, ¬ (l.fermionic ↔ m.fermionic) → L.Z n l m = 0
  probability : IsProbabilityMeasure P
  sectors : ∀ᵐ s ∂P, IsWightman (T s) ∧ Interacting (T s)
  limits : ∀ {k : ℕ} (l : Fin k → Paper.Field) (f : 𝓢(Points k,ℂ)), TimeOrdered f →
    Integrable (fun s => (T s).schwinger l f) P ∧
    Tendsto (fun n => latticeCorrelation (N:=L.N n) (L.a n) (L.β n) L.c (L.Z n) l f)
      atTop (𝓝 (∫ s, (T s).schwinger l f ∂P))

variable {L}
theorem Realizes.averages (h : L.Realizes P T) (k : ℕ) : Averages P T L.table k := by
  intro l f hf
  exact ⟨(h.limits l f hf).1,(h.limits l f hf).2.limUnder_eq⟩

theorem Realizes.pass_iff (h : L.Realizes P T) (B : TestFamily) (hc : Controlled P T 6) :
    Passes B (measurements B L.table) ↔ CommonWard P T :=
  common_iff B h.sectors (fun {_} _ => h.averages _) hc

theorem Realizes.finite_iff (h : L.Realizes P T) (B : TestFamily) (hf : FiniteSectors P T) :
    Passes B (measurements B L.table) ↔ CommonWard P T := by
  haveI := h.probability
  exact h.pass_iff B (hf.controlled (h.sectors.mono fun _ => And.left) 6)

theorem Realizes.construct (h : L.Realizes P T) (B : TestFamily) (hc : Controlled P T 6)
    (hp : Passes B (measurements B L.table)) : Paper.SuperYangMills :=
  construction_iff.mpr
    ⟨L.c,L.N,L.a,L.β,L.Z,S,_,P,T,h.cutoff,h.positive,h.spacing,h.period,h.coupling,h.parity,
      h.probability,((h.pass_iff B hc).mp hp).sectors,h.limits⟩

theorem Realizes.of_finite (h : L.Realizes P T) (B : TestFamily) (hf : FiniteSectors P T)
    (hp : Passes B (measurements B L.table)) : Paper.SuperYangMills := by
  haveI := h.probability
  exact h.construct B (hf.controlled (h.sectors.mono fun _ => And.left) 6) hp

end Regulators
end ChargeLimit.Ordered
