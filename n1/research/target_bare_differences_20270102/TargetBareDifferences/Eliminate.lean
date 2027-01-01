import TargetBareDifferences.Regularity
import TargetBareDifferences.Equations
import TargetBareDifferences.Independence

/-! Exact equivalence for fixed lower data. Derivatives are built at every label. Only the original finite sector enters the three tests. -/

namespace TargetBareDifferences
noncomputable section
open Matrix Paper TargetReconstruction Filter Topology
open TargetProductBridge
open TargetReconstruction.Bounds (word disjoined_word InSpace)
open TargetReconstruction.Bounds.Diagonal (fits_update)
open scoped SchwartzMap ContDiff
variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {X : RawArray p N Z} {ι : Bare →ₗ[ℂ] X.R} {mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare}
  {ref : (Field → ℂ) →ₗ[ℂ] Bare} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}
  {V : Type} [AddCommGroup V] [Module ℂ V] {π : X.R →ₗ[ℂ] V}
variable {φ ψ : ℕ → ℕ} {S : ℕ → Word X.R → ℂ} {W : Word X.R → ℂ} {W' : Word V → ℂ}

open Complex

theorem remove_d
    (h : IsBare X mix ι) (null : NullReference X ι c β ref)
    (B : BareCentralDiff p N mix)
    (hc : IsCutoff c) (hp : ∀ m, 0 < p m)
    (hN : ∀ m, Tendsto (fun n => (N m n : ℝ)) atTop atTop)
    (hp' : Tendsto p atTop atTop)
    (cells : ∃ ℓ > 0, ∀ᶠ m in atTop, ∃ H : ℕ, p m = 2 * H * ℓ)
    (hφ : StrictMono φ) (hψ : StrictMono ψ)
    (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W) (laws : X.Laws S)
    (o : Ops V) (j : (Field → ℂ) →ₗ[ℂ] V) (onto : Function.Surjective π)
    (ker : ∀ (g : X.E) r, π r = 0 → π (g • r) = 0)
    (rot : ∀ A B : SL2, RightAngle A B → ∀ r, π (X.turn (A,B) • r) = o.rot (A,B) (π r))
    (star : ∀ r, π (X.θ • r) = o.star (π r))
    (label : ∀ u, π (X.b u) = timed j u)
    (faithful : ∀ u, timed j u = 0 → X.b u = 0)
    (hl : ∀ w : Word X.R, Disjoined w → W' (w.map fun e => (π e.1, e.2)) = W w)
    (M : Submodule ℂ V) (mom : MomentumOn W' M) (approxM : Approximated W' M)
    (δ : Fin 2 → V →ₗ[ℂ] V) (z y w : ℂ) (R : Fin 4 → V) (n : Fin 4 → Fin 4 → V → ℂ)
    (zero : ∀ α β (a b : Word V) (v : V) (t : Test), LabelsIn M (a ++ (v,t) :: b) →
      Disjoined (a ++ (v,t) :: b) →
      W' (a ++ (δ α (δ β v) + δ β (δ α v),t) :: b) = 0)
    (spin : ∀ ρ σ k (i : Fin (k+1)) (u : Fin (k+1) → V) x, Function.Injective x →
      Tendsto (fun r => fluxOut (fun μ p =>
        ((p - x i) ρ : ℂ) * pointsOf W' (k+2) (Fin.cons p x) (Fin.cons (stressOf o j δ z y μ σ) u) -
        ((p - x i) σ : ℂ) * pointsOf W' (k+2) (Fin.cons p x) (Fin.cons (stressOf o j δ z y μ ρ) u))
        (x i) r) (𝓝[>] 0)
        (𝓝 (pointsOf W' (k+1) x (Function.update u i (turnGenerator o ρ σ (u i))) +
          n ρ σ (u i) * pointsOf W' k (fun j => x (i.succAbove j)) fun j => u (i.succAbove j))))
    (mean : ∀ ρ σ v x, pointsOf W' 1 x (fun _ => turnGenerator o ρ σ v) = 0)
    (nw : w ≠ 0)
    (upper : ∀ α, NullOn W' M (δ α (j (TargetReconstruction.unit (.bilinear true))) -
      w • j (varied α)))
    (lower : ∀ α, NullOn W' M (δ α (j (TargetReconstruction.unit (.bilinear false))))) :
    (∃ d, AlgebraOn W' M d δ (fun α => o.adjointVariation (δ α)) ∧
      LowerVariation o W' M j d δ z y R n ∧ LowerLaws W' M j d δ z y w) ↔
    mixedTest W' M δ (fun α => o.adjointVariation (δ α)) ∧
    skewTest W' M (variationTensor o j δ z y) R ∧ currentTest W' M j z y := by
  obtain ⟨s,hs⟩ := choose_pair h onto
  have lin := ordered_linear hc hp hp' hψ hS hW hl onto
  have shifts := move_lift h null B hc hp hN hp' hφ hψ hS hW hl hs
  have derived := lifted_derivative h null B hc hp hN hp' cells hφ hψ hS hW laws o j onto ker rot star label faithful hl M mom approxM hs
  constructor
  · rintro ⟨d,a,b,c⟩
    have obs := (before_derivatives hc hp hN hp' cells hφ hψ hS hW laws o j onto ker rot star label faithful hl M mom approxM).2
    have moved := any_action (d' := d) obs derived c.derivative shifts
    exact ⟨((algebra_iff lin moved M _ _).mp a).1,
      (antisymmetric_iff lin moved M _ _).mp b.antisymmetric,
      (conservation_iff lin moved M _ _ _).mp c.conserved⟩
  · rintro ⟨a,b,c⟩
    exact ⟨action π ι ref B.D s,
      (algebra_iff lin shifts M _ _).mpr ⟨a,zero⟩,
      ⟨(antisymmetric_iff lin shifts M (variationTensor o j δ z y) R).mpr b,spin,mean⟩,
      ⟨derived,(conservation_iff lin shifts M j z y).mpr c,nw,upper,lower⟩⟩

end
end TargetBareDifferences

#print axioms TargetBareDifferences.remove_d
