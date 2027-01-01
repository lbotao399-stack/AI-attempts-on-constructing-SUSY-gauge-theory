import TargetLabelMotion.Physical

/-! Supply the exact energy field used in OneInputs.arrays.
The physical input at zero is asked along every eligible sequence having that limit.
This is not an application of the selection theorem. -/

namespace TargetLabelMotion
open Matrix Complex TargetReconstruction Paper
open scoped ComplexConjugate
noncomputable section
open Filter
open scoped Topology

theorem at_stage {P : Energy.Schedules} {x B : ℝ} {k m : ℕ → ℕ} {H r e : ℕ → ℝ}
    (E : P.Estimates) (hx : x ∈ P.model.window)
    (hk : StrictMono k) (hm : StrictMono m)
    (seen : ∀ i, P.model.Seen x (m i) k (H i) (r i))
    (bound : ∀ i, H i ≤ B)
    (en : ∀ i, Tendsto (fun j => P.model.en (m i) (k j) x) atTop (𝓝 (e i)))
    {Z : ℕ → ℕ → Matrix Field Field ℂ}
    {mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare} {ref : (Field → ℂ) →ₗ[ℂ] Bare}
    (he : Equivariant ref)
    {X : RawArray (fun i => P.p (m i)) (fun i j => P.n 0 (m i) (k j)) Z}
    {ι : Bare →ₗ[ℂ] X.R} (h : IsBare X mix ι)
    (hn : NullReference X ι P.c (fun i j => (P.b 0 (m i) (k j) x).re) ref)
    (supply : ∀ (φ ψ : ℕ → ℕ) (S : ℕ → Word X.R → ℂ) (W : Word X.R → ℂ),
      StrictMono φ → ∀ hψ : StrictMono ψ,
      ∀ hS : X.CutoffLimit P.c (fun i j => (P.b 0 (m i) (k j) x).re) φ S, ∀ hW : PeriodLimit ψ S W,
      (∃ A, ∃ᶠ i in atTop, e (ψ i) ≤ A) ∧
      (Tendsto (fun i => e (ψ i)) atTop (𝓝 0) →
        (∃ q, test (fun i => P.p (m i)) (fun i j => P.n 0 (m i) (k j))
          P.c (fun i j => (P.b 0 (m i) (k j) x).re) mix ref φ ψ q) ∧
        let π := projection (X := X) (ψ := ψ) P.cutoff (P.periods.comp (hm.comp hψ).tendsto_atTop) hS hW
        ∀ s : profiles W →ₗ[ℂ] Bare, (∀ v, π (ι (s v)) = v) →
        ∃ (o : Ops (profiles W)) (d : Fin 4 → profiles W →ₗ[ℂ] profiles W)
          (δ : Fin 2 → profiles W →ₗ[ℂ] profiles W) (z y w : ℂ)
          (R : Fin 4 → profiles W) (n : Fin 4 → Fin 4 → profiles W → ℂ) (M : Submodule ℂ (profiles W)),
        (∀ A B : SL2, RightAngle A B → ∀ v, π (X.turn (A,B) • ι v) = o.rot (A,B) (π (ι v))) ∧
        (∀ r, π (X.θ • r) = o.star (π r)) ∧
        (∀ l, oriented l → π (ι (ref (removeTime (covariance (upper 1) l)))) =
          o.rot (upper 1,upper 1) (π (ι (ref (removeTime (unit l)))))) ∧
        FiniteDimensional ℂ M ∧ Approximated (pull W ι s) M ∧ MomentumOn (pull W ι s) M ∧
        AlgebraOn (pull W ι s) M d δ (fun α => o.adjointVariation (δ α)) ∧
        LowerVariation o (pull W ι s) M (read X π) d δ z y R n ∧
        LowerLaws (pull W ι s) M (read X π) d δ z y w ∧
        UpperFluxLaws o (pointsOf (pull W ι s)) (read X π) δ z y ∧
        ShortDistance o (pointsOf (pull W ι s)) (read X π))) :
    (∀ (φ ψ : ℕ → ℕ) (S : ℕ → Word X.R → ℂ) (W : Word X.R → ℂ),
     StrictMono φ → StrictMono ψ → X.CutoffLimit P.c (fun i j => (P.b 0 (m i) (k j) x).re) φ S → PeriodLimit ψ S W →
     ∃ (ℓ : ℝ) (t : ℕ → ℕ), StrictMono t ∧
       Tendsto (fun i => e (ψ (t i))) atTop (𝓝 ℓ) ∧ (ℓ ≤ 0 → Nonempty (LimitData X W))) := by
  apply (scheduled E hx hk hm seen bound en X).mpr
  intro φ ψ S W hφ hψ hS hW
  obtain ⟨cap,small⟩ := supply φ ψ S W hφ hψ hS hW
  refine ⟨cap,fun hzero => ?_⟩
  obtain ⟨⟨q,panel⟩,data⟩ := small hzero
  have hp : Tendsto (fun i => P.p (m (ψ i))) atTop atTop := P.periods.comp (hm.comp hψ).tendsto_atTop
  obtain ⟨s,es⟩ := bare_section h P.cutoff hp hS hW hφ hn
  obtain ⟨o,d,δ,z,y,w,R,n,M,hr,hs,a,f,ap,mo,al,vr,l,fl,i⟩ := data s es
  exact ⟨from_measurements h P.cutoff hp hS hW hφ hn he panel s es hr hs a f ap mo al vr l fl i⟩

end
end TargetLabelMotion

#print axioms TargetLabelMotion.at_stage
