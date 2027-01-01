import TargetFree.Perturb

/-! The finite connected pair is read in the original bare expectation and the same two nested limits. -/

namespace TargetFree
open TargetLabelMotion
open Matrix Complex TargetReconstruction Paper
open scoped ComplexConjugate
noncomputable section

open Filter
open scoped Topology

variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {X : RawArray p N Z} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}
variable {φ ψ : ℕ → ℕ} {S : ℕ → Word X.R → ℂ} {W : Word X.R → ℂ}
variable {mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare} {ι : Bare →ₗ[ℂ] X.R}
  {ref : (Field → ℂ) →ₗ[ℂ] Bare}

def covariance {R : Type} [AddCommGroup R] (D : Word R → ℂ) (m : Bare → R)
    (F G : Tests) (u : Panel → Bare) (v : Labels → Bare) : Matrix Panel Panel ℂ :=
  cross (rawPairs D m F G u v) (leftValues D m F u) (rightValues D m G v)

def finiteWord (p : ℕ → ℝ) (N : ℕ → ℕ → ℕ+) (c : SU2 → ℝ)
    (β : ℕ → ℕ → ℝ) (mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare) (φ ψ : ℕ → ℕ) (t : ℕ × ℕ) (w : Word Bare) : ℂ :=
  readAt p N c β mix φ ψ w t

variable {F G : Tests}

theorem covariance_limit (h : IsBare X mix ι) (hp : Tendsto (fun i => p (ψ i)) atTop atTop)
    (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W)
    (sep : ∀ i j, Separated (F i) (G j)) (u : Panel → Bare) (v : Labels → Bare)
    (i j : Panel) :
    Tendsto (fun t => covariance (finiteWord p N c β mix φ ψ t) id F G u v i j)
      stages (𝓝 (covariance W ι F G u v i j)) := by
  have s := sep i.1 j.1
  have e : Disjoined [(u i,F i.1),(v j.2,G j.1)] :=
    (lastSlot s (u i)).disjoint (v j.2)
  have l : Disjoined [(u i,F i.1)] := by simp [Disjoined,s.1]
  have r : Disjoined [(v j.2,G j.1)] := by simp [Disjoined,s.2.1]
  exact (readAt_limit h hp hS hW e).sub ((readAt_limit h hp hS hW l).mul (readAt_limit h hp hS hW r))

theorem covariance_close (h : IsBare X mix ι) (hp : Tendsto (fun i => p (ψ i)) atTop atTop)
    (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W)
    (sep : ∀ i j, Separated (F i) (G j)) (u : Panel → Bare) (v : Labels → Bare)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t in stages, close (covariance W ι F G u v)
      (covariance (finiteWord p N c β mix φ ψ t) id F G u v) ε := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  filter_upwards [Metric.tendsto_nhds.mp (covariance_limit h hp hS hW sep u v i j) ε he]
    with t ht
  rw [dist_comm,dist_eq_norm] at ht
  exact ht.le

theorem rebase {R : Type} [AddCommGroup R] (D : Word R → ℂ) (m : Bare → R)
    (F G : Tests) (u : Panel → Bare) (v : Labels → Bare)
    (a b : Panel → ℂ) :
    subtracted D m F G u v a b =
      covariance D m F G u v + outer (leftValues D m F u - a) (rightValues D m G v - b) :=
  adjusted _ _ _ _ _

end
end TargetFree

#print axioms TargetFree.covariance
#print axioms TargetFree.finiteWord
#print axioms TargetFree.covariance_limit
#print axioms TargetFree.covariance_close
#print axioms TargetFree.rebase
