import TargetBareDifferences.Insertion

/-! Recover the two outputs of pointsFromWords before any differential or Ward identities. This uses the label section of the original array. -/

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

open MeasureTheory

theorem before_derivatives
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
    (M : Submodule ℂ V) (mom : MomentumOn W' M) (approxM : Approximated W' M) :
    (∀ k v, ContDiffOn ℝ ∞ (fun y => pointsOf W' k y v) {y | Function.Injective y}) ∧
    ∀ w, Disjoined w → W' w = value (pointsOf W') w := by
  have ss (v) : o.star (o.star v) = v := by
    obtain ⟨r,rfl⟩ := onto v
    rw [← star, ← star, smul_smul, X.θ_sq, one_smul]
  have sr (A B C D : SL2) (h : RightAngle A B) (a : TargetReconstruction.IsConj B C)
      (b : TargetReconstruction.IsConj A D) (v) :
      o.star (o.rot (A,B) v) = o.rot (C,D) (o.star v) := by
    obtain ⟨r,rfl⟩ := onto v
    rw [← rot A B h, ← star, ← star, ← rot C D (h.swap a b), smul_smul, smul_smul,
      X.θ_turn A B C D h a b]
  let raw : RawFields o (timed j) c (fun m => p (ψ m)) (fun m n => N (ψ m) (φ n))
      (fun m n => β (ψ m) (φ n)) (fun m n => Z (ψ m) (φ n)) :=
    { R := X.R, E := X.E, s := X.s, semilinear := X.semilinear
      π := π, onto := onto, kernel := ker, P := X.turn (-1,-1)
      par := rot _ _ BareArray.minus_angle
      Φ := fun m n => X.Φ (ψ m) (φ n)
      tame := fun m n => X.tame (ψ m) (φ n)
      parity := fun m n => X.parity (ψ m) (φ n)
      step := fun m n => X.step (ψ m) (φ n)
      b := X.b, label := label, faithful := faithful, stable := X.stable
      target := fun m n => X.target (ψ m) (φ n)
      S := fun m => S (ψ m), cutoffs := fun m => hS (ψ m)
      rotation := fun A B g => ⟨X.turn (A,B),rot A B g,fun m => laws.rotation (ψ m) A B g⟩
      reflection := ⟨X.θ,star,fun m => laws.reflection (ψ m)⟩
      many := fun A => by
        obtain ⟨L,K,r,H⟩ := laws.many A
        exact ⟨L,K,r,hψ.tendsto_atTop.eventually H⟩ }
  obtain ⟨_,_,F,C,_,_,_,hC,hT,hR,hword⟩ := fieldsFromRaw V o (timed j) c _ _ _ _ ss sr
    (hp'.comp hψ.tendsto_atTop)
    (cells.imp fun ℓ h => ⟨h.1,hψ.tendsto_atTop.eventually h.2⟩) raw
  have period : PeriodicLaws o (fun m => p (ψ m)) C :=
    periodicLaws_of_parts (fun m => firstLaws_of_target targetCutoffs firstFromCutoff o
      (F m) (hp (ψ m)) hc ((hN (ψ m)).comp hφ.tendsto_atTop) (hC m)) hT hR
  have t := hword W' fun w h => (hl w h).symm ▸ hW w h
  exact pointsFromWords V o W' _ C period
    ⟨t,momentumFromLower V o W' _ C period t M mom approxM⟩

theorem lifted_derivative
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
    {s : V →ₗ[ℂ] Pair} (hs : lifts X ι π s) :
    ∀ μ v, Deriv.IsDerivative (pointsOf W') μ v (action π ι ref B.D s μ v) := by
  obtain ⟨smooth,read⟩ := before_derivatives hc hp hN hp' cells hφ hψ hS hW laws o j onto ker rot star label faithful hl M mom approxM
  exact isDerivative_of_smeared_product_words smooth read
    (from_lift h null B hc hp hN hp' hφ hψ hS hW hl hs)

end
end TargetBareDifferences

#print axioms TargetBareDifferences.before_derivatives
#print axioms TargetBareDifferences.lifted_derivative
