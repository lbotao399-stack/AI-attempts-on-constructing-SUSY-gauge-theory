import Recon.Proof.FieldApprox
import Recon.Proof.PointChain
import Recon.Proof.Damping
import Recon.Stmt.Swap

/-! # The node `PairBoundary`, from `PointPairing`

By `PointPairing` the function in the tube is a scalar product of vectors at complex points. `PointField.step` integrates the points of the two
fields and gives `e^{-εH} φ_P(h) e^{-εH} φ_Q(g)`. This tends to `φ_P(h) φ_Q(g)` by the energy bounds. -/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace Topology
open MeasureTheory Filter Complex GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Sectors LatticeDag.FieldNodes

-- This instance on `Pts E k` also applies to `E4`, beside the usual one.
attribute [-instance] SchwartzKernel.instMeasurableSpacePts

namespace Recon.PairB

variable {T : Theory} {κ : ℝ → Test} {A : ∀ k, (Fin k → T.L) → (Fin k → Fin 4 → ℂ) → T.U.smooth}

/-- The two points in front of `z'`, as in `PairBoundary`. -/
def two {m : ℕ} (ε : ℝ) (z' : Fin m → Fin 4 → ℂ) (x y : E4) : Fin (m + 1 + 1) → Fin 4 → ℂ :=
  Fin.cons (up ε x) (upAll ε (Fin.cons (up ε y) (upAll ε z') : Fin (m + 1) → Fin 4 → ℂ))

theorem two_mem {m : ℕ} {ε : ℝ} (hε : 0 < ε) {z' : Fin m → Fin 4 → ℂ} (hz' : z' ∈ tubeP m) (x y : E4) : two ε z' x y ∈ tubeP (m + 1 + 1) :=
  step_mem (step_mem hz' y hε) x hε

theorem two_cont {m : ℕ} (ε : ℝ) (z' : Fin m → Fin 4 → ℂ) : Continuous fun q : E4 × E4 => two ε z' q.1 q.2 := by
  refine continuous_pi fun j => ?_
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) j <;> refine continuous_pi fun μ => ?_ <;>
    simp only [two, up, upAll, Fin.cons_zero, Fin.cons_succ] <;> fun_prop

/-- The field `φ(h)` after a heat operator, moved to the left side. -/
theorem exists_left (hT : FieldLaws T) (V : T.L) (h f : Test) (u : T.H) : ∃ u' : T.H, ∀ c : T.U.smooth,
    ⟪u, Band.smear T.U f (T.field V h c)⟫_ℂ = ⟪u', (c : T.H)⟫_ℂ := by
  obtain ⟨g, hg⟩ := exists_adjoint f
  refine ⟨T.field (T.star V) (GoT.Deriv.cj h) ⟨Band.smear T.U g u, Band.smear_mem_smooth T.U g u⟩, fun c => ?_⟩
  rw [hg]
  exact hT.field_star V h _ (fun _ => rfl) c ⟨Band.smear T.U g u, _⟩

/-- The integral over the two points. -/
theorem two_step (hT : FieldLaws T) (hA : PointField T κ A) {m : ℕ} (V' : Fin m → T.L) (P Q : T.L) {z' : Fin m → Fin 4 → ℂ} (hz' : z' ∈ tubeP m)
    {h g : Test} (ch : HasCompactSupport h) (cg : HasCompactSupport g) {ε : ℝ} (hε : 0 < ε) (u : T.H) :
    ∫ x : E4, ∫ y : E4, h x * g y * ⟪u, (A (m + 1 + 1) (Fin.cons P (Fin.cons Q V')) (two ε z' x y) : T.H)⟫_ℂ =
      ⟪u, Band.smear T.U (κ ε) (T.field P h (Energy.act T.U (κ ε) (T.field Q g (A m V' z'))))⟫_ℂ := by
  let L : Fin (m + 1 + 1) → T.L := Fin.cons P (Fin.cons Q V')
  have c : Continuous (Function.uncurry fun x y : E4 => h x * g y * ⟪u, (A (m + 1 + 1) L (two ε z' x y) : T.H)⟫_ℂ) :=
    ((h.continuous.comp continuous_fst).mul (g.continuous.comp continuous_snd)).mul
      (continuous_const.inner ((hA.cont _ L).comp_continuous (two_cont ε z') fun q => two_mem hε hz' q.1 q.2))
  have k : HasCompactSupport (Function.uncurry fun x y : E4 => h x * g y * ⟪u, (A (m + 1 + 1) L (two ε z' x y) : T.H)⟫_ℂ) := by
    refine HasCompactSupport.intro (IsCompact.prod ch cg) fun q hq => ?_
    by_cases a : q.1 ∈ tsupport h
    · have b : q.2 ∉ tsupport g := fun b => hq ⟨a, b⟩
      simp [Function.uncurry, image_eq_zero_of_nmem_tsupport b]
    · simp [Function.uncurry, image_eq_zero_of_nmem_tsupport a]
  rw [integral_integral_swap_of_hasCompactSupport c k]
  obtain ⟨u', hu⟩ := exists_left hT P h (κ ε) u
  rw [hu]
  refine Eq.trans ?_ (hA.step m (Fin.cons Q V') g cg ε hε z' hz' u')
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have s := hA.step (m + 1) L h ch ε hε _ (step_mem hz' y hε) u
  refine Eq.trans ?_ (congrArg (g y * ·) (s.trans (hu _)))
  show _ = g y * _
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun x => (by intros; ring : ∀ a b c : ℂ, a * b * c = b * (a * c)) _ _ _)

/-- `e^{-εH} φ(h) e^{-εH} v → φ(h) v`. -/
theorem two_lim (hT : Core T) (hκ : IsHeat κ) (P : T.L) (h : Test) (v : T.U.smooth) :
    Tendsto (fun ε => Band.smear T.U (κ ε) (T.field P h (Energy.act T.U (κ ε) v))) (𝓝[>] 0) (𝓝 (T.field P h v : T.H)) := by
  obtain ⟨β, hβ, e⟩ := hκ
  obtain ⟨b, lim⟩ := damping T.H T.U hT.spectrum β κ hβ e
  have z0 (v : T.U.smooth) : T.U.energy 0 v = v := by simp [PoincareRep.energy]
  have a := field_lim_vector hT.laws P h (x := fun ε => Energy.act T.U (κ ε) v) (l := 𝓝[>] 0) (y := v) (fun k => by
    simp only [Energy.energy_act]; exact lim (T.U.energy k v)) 0
  simp only [z0] at a
  have d := (tendsto_iff_norm_sub_tendsto_zero.mp a)
  have r : Tendsto (fun ε => Band.smear T.U (κ ε) ((T.field P h (Energy.act T.U (κ ε) v) : T.H) - T.field P h v)) (𝓝[>] 0) (𝓝 0) :=
    squeeze_zero_norm' (by filter_upwards [self_mem_nhdsWithin] with ε hε using b ε hε _) d
  simpa using r.add (lim (T.field P h v))

/-- **The node `PairBoundary`**, from `PointPairing`. -/
theorem _root_.Recon.pairBoundary (hP : PointPairing) : PairBoundary := by
  intro T hT κ hκ A hA W hW k m V V' P Q z hz z' hz' h g ch cg
  refine ((tendsto_const_nhds (x := (A k V z : T.H))).inner (two_lim hT hκ P h (T.field Q g (A m V' z')))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [← two_step hT.laws hA V' P Q hz' ch cg hε]
  refine integral_congr_ae (Eventually.of_forall fun x => integral_congr_ae (Eventually.of_forall fun y => ?_))
  exact congrArg (h x * g y * ·) (hP T hT κ hκ A hA W hW k (m + 1 + 1) V _ z hz _ (two_mem hε hz' x y))

example (hP : PointPairing) : PairBoundary := pairBoundary hP

end Recon.PairB
