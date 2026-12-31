import TargetReconstruction.FluxInputs.Nodes

/-! # The commutator (step 1) from functions on the tube -/

namespace TargetReconstruction.Flux
open Matrix Complex MeasureTheory Filter Paper
open scoped Topology ContDiff SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- The point with the real coordinates `ξ` in space and the complex time `s`. -/
def event (ξ : Fin 3 → ℝ) (s : ℂ) : Fin 4 → ℂ := Fin.snoc (α := fun _ => ℂ) (fun i => (ξ i : ℂ)) s

/-- `J` stands at `x`, to the left of the field `i`. The other fields stand at `p`. -/
def leftOf (T : Theory V) (J : V) {k : ℕ} (i : Fin k) (u : Fin k → V) (p : Fin k → Fin 4 → ℂ) (x : Fin 4 → ℂ) : ℂ :=
  T.continued (i.castSucc.insertNth (α := fun _ => V) J u) (i.castSucc.insertNth (α := fun _ => Fin 4 → ℂ) x p)

/-- `J` stands at `x`, to the right of the field `i`. The sign of the exchange is in `o.par`. -/
def rightOf (o : Ops V) (T : Theory V) (J : V) {k : ℕ} (i : Fin k) (u : Fin k → V) (p : Fin k → Fin 4 → ℂ) (x : Fin 4 → ℂ) : ℂ :=
  T.continued (i.succ.insertNth (α := fun _ => V) J (Function.update u i (o.par (u i)))) (i.succ.insertNth (α := fun _ => Fin 4 → ℂ) x p)

/-- **Step 1 (a).** At a real point `x`, spacelike to the real point of the field `i`, the two orders have one analytic continuation. -/
def ExchangeNode : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (G : Points V), Euclidean o G → ∀ T : Theory V, Wightman o T → Regular T → Continues T G →
    ∀ J : V, o.par J = -J → ∀ (k : ℕ) (i : Fin k) (u : Fin k → V) (p : Fin k → Fin 4 → ℂ) (x y : Space), p ∈ tube k → (p i = fun μ => (y μ : ℂ)) → lorentzForm (x-y) (x-y) < 0 →
      ∃ (N : Set ((Fin k → Fin 4 → ℂ) × (Fin 4 → ℂ))) (E : (Fin k → Fin 4 → ℂ) × (Fin 4 → ℂ) → ℂ), IsOpen N ∧ (p, fun μ => (x μ : ℂ)) ∈ N ∧ DifferentiableOn ℂ E N ∧
        (∀ q ∈ N, i.castSucc.insertNth (α := fun _ => Fin 4 → ℂ) q.2 q.1 ∈ tube (k+1) → E q = leftOf T J i u q.1 q.2) ∧
        ∀ q ∈ N, i.succ.insertNth (α := fun _ => Fin 4 → ℂ) q.2 q.1 ∈ tube (k+1) → E q = rightOf o T J i u q.1 q.2

/-- The equal-time commutator, for functions on the tube. The bound is uniform on compact sets of points. -/
def Jump (o : Ops V) (T : Theory V) (J : V) (D : V →ₗ[ℂ] V) : Prop :=
  ∀ (τ ρ r : ℝ) (b : (Fin 3 → ℝ) → ℝ), 0 ≤ τ → 0 ≤ ρ → τ + 2 * ρ < r → ContDiff ℝ ∞ b → HasCompactSupport b → (∀ y, ∑ i, y i ^ 2 ≤ r ^ 2 → b y = 1) →
    ∀ (k : ℕ) (i : Fin k) (u : Fin k → V) (K : Set (Fin k → Fin 4 → ℂ)), IsCompact K → K ⊆ tube k → (∀ p ∈ K, ∃ y : Space, ‖y‖ ≤ ρ ∧ p i = fun μ => (y μ : ℂ)) →
      ∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε, 0 < ε → ε < ε₀ → ∀ p ∈ K, ∀ s : ℝ, |s| ≤ τ →
        ‖(∫ ξ, (b ξ : ℂ) * leftOf T J i u p (event ξ (s - ε * I))) - (∫ ξ, (b ξ : ℂ) * rightOf o T J i u p (event ξ (s + ε * I))) -
          T.continued (Function.update u i (D (u i))) p‖ ≤ C * ε

/-- **Step 1 (b).** -/
def JumpNode : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (G : Points V), Euclidean o G → ∀ T : Theory V, Wightman o T → Regular T → Continues T G →
    ∀ (J : Fin 4 → V) (D : V →ₗ[ℂ] V), (∀ μ, o.par (J μ) = -J μ) → Conserved G J → Bump o G J D → Jump o T (J 3) D

/-- **Step 1 (c).** -/
def SmearNode : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (G : Points V), Euclidean o G → ∀ T : Theory V, Wightman o T → Regular T → Continues T G →
    ∀ (J : V) (D : V →ₗ[ℂ] V), o.par J = -J → Jump o T J D → Commutes o T J D

theorem commuteNode_of (h1 : JumpNode) (h2 : SmearNode) : CommuteNode :=
  fun V _ _ o G E T W R C J D hJ hc hb => h2 V o G E T W R C (J 3) D (hJ 3) (h1 V o G E T W R C J D hJ hc hb)

end
end TargetReconstruction.Flux
