import GapFromTarget.Theorem
import GapFromTarget.Dictionary.Steps
import GapFromTarget.Dictionary.Gap
import TargetReconstruction.ChargeExtension
import TargetReconstruction.Root.Algebra
import TargetReconstruction.Root.Compose
import TargetReconstruction.Root.Laws
import TargetReconstruction.Root.Target

/-!
# The target theory of one sector has a mass gap

For almost every sector: the charges extend to all smooth vectors (`chargeExtension`), so the sector is a `GoT.Theory` (`Dictionary.Sector.theory`) with the clauses of
`gap`. The restriction to the fields of the target is the same as in `TargetReconstruction.targetNode_of`; it keeps the gap, because it is a part of the sector.
-/

noncomputable section
open Complex MeasureTheory Filter
open Paper (Space Field QuantumTheory IsChargeSequence)
open TargetReconstruction
open scoped Topology InnerProductSpace SchwartzMap ComplexConjugate

namespace GapFromTarget.Compose
open TargetReconstruction.Compose (Good Matches)

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {o' : Ops (Field → ℂ)} {j : (Field → ℂ) →ₗ[ℂ] V} {d : Fin 4 → V →ₗ[ℂ] V}
  {δ δstar : Fin 2 → V →ₗ[ℂ] V} {z y w : ℂ} {F : TargetReconstruction.Theory V} {Q Qstar : Fin 2 → F.domain →ₗ[ℂ] F.H}

/-- The charges on words give a sector with charges on all smooth vectors. -/
theorem sector (W : Wightman o F) (r : Regular F) (u : F.Unique) (L : FieldLaws F j δ δstar z y w) (C : Charges o F j δ δstar z y Q Qstar)
    (hd : ∀ μ v (f f' : TargetReconstruction.Test), (∀ x, f' x = fderiv ℝ f x (EuclideanSpace.single μ 1)) → ∀ ψ : F.domain,
      F.field (d μ v) f ψ = (if μ = 3 then I else -1 : ℂ) • F.field v f' ψ) :
    ∃ S : Dictionary.Sector o d δ δstar F, ∀ α, ∀ ψ ∈ F.words Set.univ, (S.Q α ψ : F.H) = Q α ψ := by
  obtain ⟨Q', Qstar', laws, same, vac⟩ := chargeExtension V o F δ δstar Q Qstar W r u ⟨C.adjoint, C.variation, C.variation_star, C.covariant⟩
    (fun α β v f df h ψ => by
      simpa only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply] using LinearMap.congr_fun (L.algebra α β v f df h) ψ)
    (fun α β v f ψ => LinearMap.congr_fun (L.algebra_zero α β v f) ψ)
  exact ⟨⟨W, r, u, hd, Q', Qstar', laws, vac⟩, fun α ψ h => (same α ψ h).1⟩

/-- Choose a target in each sector, keeping the original continuation even on the exceptional set. -/
theorem chooseFamily {S : Type} [MeasurableSpace S] {P : Measure S} {F : S → TargetReconstruction.Theory V} (p : QuantumTheory → Prop)
    (h : ∀ᵐ s ∂P, ∃ U, p U ∧ Matches (F s) j U) :
    ∃ U : S → QuantumTheory, (∀ᵐ s ∂P, p (U s)) ∧ ∀ s, Matches (F s) j (U s) := by
  have pick : ∀ s, ∃ U, Matches (F s) j U ∧ ((∃ W, p W ∧ Matches (F s) j W) → p U) := by
    intro s
    by_cases hs : ∃ W, p W ∧ Matches (F s) j W
    · obtain ⟨W, hw, hm⟩ := hs
      exact ⟨W, hm, fun _ => hw⟩
    · exact ⟨(F s).seen j, fun _ _ => rfl, fun hex => (hs hex).elim⟩
  choose U hm hg using pick
  exact ⟨U, h.mono hg, hm⟩

/-- `TargetNode` with the gap: if the sector has a mass gap, so has its restriction to the fields of the target. -/
theorem restrict (S : Dictionary.Sector o d δ δstar F) (N : Names V) (gap : GoT.MassGap (S.theory j N)) (hw : w ≠ 0) (L : TargetLabels o o' j)
    (E : FieldLaws F j δ δstar z y w) (C : Charges o F j δ δstar z y Q Qstar) (h : LogarithmicTwoPoint (F.seen j)) (h' : WickDefect (F.seen j)) :
    ∃ U, (Good U ∧ Gapped U) ∧ Matches F j U := by
  have W := S.wightman
  have hΩ : ((⟨F.vacuum, W.vacuum_mem⟩ : F.domain) : F.H) = F.vacuum := rfl
  obtain ⟨U, i, R⟩ := Restrict.exists_inclusion (o' := o') L.rot W hΩ
  have W' := R.wightman L.star L.rot W hΩ
  have wt := targetWightman o' L.target U W' (R.unique hΩ S.unique) (Target.antisymmetric R E)
  have e : ∀ {k : ℕ} (l : Fin k → Field) x, U.toTarget.continued l x = (F.seen j).continued l x :=
    fun l x => R.continued (fun n => unit (l n)) x
  exact ⟨U.toTarget, ⟨⟨wt, Target.interacting e wt h h', Target.supersymmetry algebraNode R hΩ W W' S.unique hw L E C⟩,
    S.gapped j N gap U.toTarget i (R.vacuum.trans hΩ) (fun a ψ => R.poincare a 1 ψ) (fun ψ hψ => (R.up ⟨ψ, hψ⟩).2) W'.momentum_domain⟩, e⟩

attribute [local instance] TargetReconstruction.Inputs.group TargetReconstruction.Inputs.module

/-- In almost every sector there is a target theory with a mass gap. -/
theorem targets (X : GapInputs) (T : TargetReconstruction.Theory X.V) (hT : Wightman X.o T) (hr : Regular T) (hc : Continues T X.G)
    (hn : ∀ v, IsNull X.G v → ∀ f, T.field v f = 0) {S : Type} [MeasurableSpace S] {P : Measure S} {F : S → TargetReconstruction.Theory X.V}
    (hd : Decomposes X.o T hT P F) : ∀ᵐ s ∂P, ∃ U, (Good U ∧ Gapped U) ∧ Matches (F s) X.j U := by
  obtain ⟨b, hb⟩ := X.countable
  filter_upwards [lawsNode X.V X.o X.o' X.G X.j X.d X.δ X.δstar X.z X.y X.w T hT ⟨b, hb⟩ X.euclidean hc hn X.labels X.laws S P F hd,
    Laws.derivatives hd hb X.euclidean hc X.laws, Laws.kernel hd hb, X.charge T hT hr hc hn S P F hd, X.interaction T hT hr hc hn S P F hd,
    X.half T hT hr hc hn S P F hd, X.trace_ne T hT hr hc hn S P F hd, X.curl T hT hr hc hn S P F hd, X.rotation_trivial T hT hr hc hn S P F hd,
    X.expansion T hT hr hc hn S P F hd, X.ring T hT hr hc hn S P F hd, X.condensate T hT hr hc hn S P F hd]
    with s laws der ker charge inter half trace_ne curl rotation expansion ring condensate
  obtain ⟨Q, Qstar, C, lim⟩ := charge
  obtain ⟨A, hA⟩ := sector (d := X.d) (hd.wightman s) (hd.regular s) (hd.unique s) laws C fun μ v f f' h ψ => by
    have e : Laws.partialTest μ f = f' := SchwartzMap.ext fun x => (h x).symm
    have := LinearMap.congr_fun (der μ v f) ψ
    rw [e] at this
    exact this
  have null : ∀ v, IsNull X.G v → v ∈ A.null := fun v h => ker v (hn v h)
  have fr : Nonempty (Frame X.o X.j X.d X.δ X.δstar X.names (F s) (A.theory X.j X.names)) := ⟨A.frame X.j X.names⟩
  refine restrict A X.names (gap (A.target X.j X.names) (A.steps X.j X.names X.labels X.graded (fun α => null _ (X.named.current α))
    (fun μ => null _ (X.named.axial_real μ)) (fun μ ν => null _ (X.named.stress_real μ ν)) ?_)
    ⟨half _ fr, trace_ne _ fr, curl _ fr, rotation _ fr, expansion _ fr, ring _ fr, condensate _ fr⟩) X.laws.w_ne X.labels laws C inter.1 inter.2
  intro α h hh ψ hψ χ hχ
  rw [hA α χ hχ]
  exact lim α h hh ψ hψ χ hχ

end GapFromTarget.Compose
