import TargetBareDifferences.Eliminate

/-! What is still required from the interacting limit. There is no derivative operator or differentiated label in this type. -/

namespace TargetBareDifferences
noncomputable section
open Matrix Paper TargetReconstruction Filter Topology Complex
open TargetProductBridge
open scoped SchwartzMap ComplexConjugate
variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {X : RawArray p N Z} {ι : Bare →ₗ[ℂ] X.R} {mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare}
  {ref : (Field → ℂ) →ₗ[ℂ] Bare} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}
  {φ ψ : ℕ → ℕ} {S : ℕ → Word X.R → ℂ} {W : Word X.R → ℂ}
structure Readings (X : RawArray p N Z) (W : Word X.R → ℂ) where
  V : Type
  [group : AddCommGroup V]
  [module : Module ℂ V]
  o : Ops V
  o' : Ops (Field → ℂ)
  j : (Field → ℂ) →ₗ[ℂ] V
  δ : Fin 2 → V →ₗ[ℂ] V
  z : ℂ
  y : ℂ
  w : ℂ
  R : Fin 4 → V
  n : Fin 4 → Fin 4 → V → ℂ
  π : X.R →ₗ[ℂ] V
  onto : Function.Surjective π
  kernel : ∀ (g : X.E) r, π r = 0 → π (g • r) = 0
  rot : ∀ A B : SL2, RightAngle A B → ∀ r, π (X.turn (A,B) • r) = o.rot (A,B) (π r)
  star : ∀ r, π (X.θ • r) = o.star (π r)
  label : ∀ u, π (X.b u) = timed j u
  faithful : ∀ u, timed j u = 0 → X.b u = 0
  W' : Word V → ℂ
  limit : ∀ w : Word X.R, Disjoined w → W' (w.map fun e => (π e.1, e.2)) = W w
  M : Submodule ℂ V
  finite : FiniteDimensional ℂ M
  approximated : Approximated W' M
  momentum : MomentumOn W' M
  mixed : mixedTest W' M δ (fun α => o.adjointVariation (δ α))
  zero : ∀ α β (a b : Word V) (v : V) (t : Test), LabelsIn M (a ++ (v,t) :: b) →
    Disjoined (a ++ (v,t) :: b) →
    W' (a ++ (δ α (δ β v) + δ β (δ α v),t) :: b) = 0
  skew : skewTest W' M (variationTensor o j δ z y) R
  spin : ∀ ρ σ k (i : Fin (k+1)) (u : Fin (k+1) → V) x, Function.Injective x →
    Tendsto (fun r => fluxOut (fun μ p =>
      ((p - x i) ρ : ℂ) * pointsOf W' (k+2) (Fin.cons p x) (Fin.cons (stressOf o j δ z y μ σ) u) -
      ((p - x i) σ : ℂ) * pointsOf W' (k+2) (Fin.cons p x) (Fin.cons (stressOf o j δ z y μ ρ) u))
      (x i) r) (𝓝[>] 0)
      (𝓝 (pointsOf W' (k+1) x (Function.update u i (turnGenerator o ρ σ (u i))) +
        n ρ σ (u i) * pointsOf W' k (fun j => x (i.succAbove j)) fun j => u (i.succAbove j)))
  mean : ∀ ρ σ v x, pointsOf W' 1 x (fun _ => turnGenerator o ρ σ v) = 0
  conserved : currentTest W' M j z y
  w_ne : w ≠ 0
  upper : ∀ α, NullOn W' M (δ α (j (TargetReconstruction.unit (.bilinear true))) - w • j (varied α))
  lower : ∀ α, NullOn W' M (δ α (j (TargetReconstruction.unit (.bilinear false))))
  labels : TargetLabels o o' j
  flux : UpperFluxLaws o (pointsOf W') j δ z y
  interaction : ShortDistance o (pointsOf W') j

attribute [instance] Readings.group Readings.module

theorem same_limit
    (h : IsBare X mix ι) (null : NullReference X ι c β ref)
    (B : BareCentralDiff p N mix)
    (hc : IsCutoff c) (hp : ∀ m, 0 < p m)
    (hN : ∀ m, Tendsto (fun n => (N m n : ℝ)) atTop atTop)
    (hp' : Tendsto p atTop atTop)
    (cells : ∃ ℓ > 0, ∀ᶠ m in atTop, ∃ H : ℕ, p m = 2 * H * ℓ)
    (hφ : StrictMono φ) (hψ : StrictMono ψ)
    (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W) (laws : X.Laws S) :
    Nonempty (LimitData X W) ↔ Nonempty (Readings X W) := by
  constructor
  · rintro ⟨Y⟩
    obtain ⟨a,b,r⟩ := (remove_d h null B hc hp hN hp' cells hφ hψ hS hW laws Y.o Y.j Y.onto
      Y.kernel Y.rot Y.star Y.label Y.faithful Y.limit Y.M Y.momentum Y.approximated
      Y.δ Y.z Y.y Y.w Y.R Y.n Y.algebra.zero Y.variation.spin Y.variation.mean
      Y.laws.w_ne Y.laws.upper Y.laws.lower).mp ⟨Y.d,Y.algebra,Y.variation,Y.laws⟩
    exact ⟨⟨Y.V,Y.o,Y.o',Y.j,Y.δ,Y.z,Y.y,Y.w,Y.R,Y.n,Y.π,Y.onto,Y.kernel,Y.rot,Y.star,
      Y.label,Y.faithful,Y.W',Y.limit,Y.M,Y.finite,Y.approximated,Y.momentum,
      a,Y.algebra.zero,b,Y.variation.spin,Y.variation.mean,r,Y.laws.w_ne,Y.laws.upper,
      Y.laws.lower,Y.labels,Y.flux,Y.interaction⟩⟩
  · rintro ⟨Y⟩
    obtain ⟨d,a,b,r⟩ := (remove_d h null B hc hp hN hp' cells hφ hψ hS hW laws Y.o Y.j Y.onto
      Y.kernel Y.rot Y.star Y.label Y.faithful Y.limit Y.M Y.momentum Y.approximated
      Y.δ Y.z Y.y Y.w Y.R Y.n Y.zero Y.spin Y.mean Y.w_ne Y.upper Y.lower).mpr
      ⟨Y.mixed,Y.skew,Y.conserved⟩
    exact ⟨⟨Y.V,Y.o,Y.o',Y.j,d,Y.δ,Y.z,Y.y,Y.w,Y.R,Y.n,Y.π,Y.onto,Y.kernel,Y.rot,Y.star,
      Y.label,Y.faithful,Y.W',Y.limit,Y.M,Y.finite,Y.approximated,Y.momentum,
      a,b,r,Y.labels,Y.flux,Y.interaction⟩⟩

end
end TargetBareDifferences

#print axioms TargetBareDifferences.Readings
#print axioms TargetBareDifferences.same_limit
