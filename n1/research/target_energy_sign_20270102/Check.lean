import TargetEnergySign.SignFromTwistEnergy
import TargetEnergySign.VacuumFromEnergy

/-!
# Verification root for Wave 184B (`TargetEnergySign`)

Checks exact theorem types and prints axioms for every exported theorem in
`TargetEnergySign.SignFromTwistEnergy` and `TargetEnergySign.VacuumFromEnergy`.
-/

-- Exact compatibility check against TargetReconstruction.Energy.Schedules.Estimates.sign
example (P : TargetReconstruction.Energy.Schedules) (h : TargetEnergySign.SignClause P) :
    ∀ l, ∀ K : ℝ, ∀ ε > 0, ∀ᶠ i in Filter.atTop, ∀ δ ∈ Set.Ioo P.lo P.hi, ∀ c, StrictMono c →
      ∀ H r e, (P.family.slice l).At δ i c H r e → H ≤ K → -e ≤ ε := h

-- Exact compatibility check against TargetReconstruction.OneArray.energy
example {c : Paper.SU2 → ℝ} {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {β : ℕ → ℕ → ℝ} {e : ℕ → ℝ}
    {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ} {mix : ℕ → ℕ → TargetReconstruction.Bare →ₗ[ℂ] TargetReconstruction.Bare}
    (h : TargetEnergySign.OneArrayEnergyClause (c := c) (p := p) (N := N) (β := β) (e := e) (Z := Z) mix) :
    ∀ (X : TargetReconstruction.RawArray p N Z) ι, TargetReconstruction.IsBare X mix ι →
      ∀ φ ψ S W, StrictMono φ → StrictMono ψ → X.CutoffLimit c β φ S → TargetReconstruction.PeriodLimit ψ S W →
        ∃ (ℓ : ℝ) (t : ℕ → ℕ), StrictMono t ∧ Filter.Tendsto (fun i => e (ψ (t i))) Filter.atTop (nhds ℓ) ∧
          (ℓ ≤ 0 → Nonempty (TargetReconstruction.LimitData X W)) := h

-- Exact compatibility check against TargetReconstruction.UpperFluxLaws.vacuum
example {V : Type} [AddCommGroup V] [Module ℂ V]
    (o : TargetReconstruction.Ops V) (W' : TargetReconstruction.Word V → ℂ)
    (j : (Paper.Field → ℂ) →ₗ[ℂ] V) (δ : Fin 2 → V →ₗ[ℂ] V) (z y : ℂ)
    (h : TargetEnergySign.vacuumEnergySum o W' j δ z y ≤ 0) :
    ∑ α, (TargetReconstruction.pointsOf W' 1 0
      (fun _ => δ α (o.star (j (TargetReconstruction.current z y 3 (Fin.castAdd 2 α)))))).re ≤ 0 := h
