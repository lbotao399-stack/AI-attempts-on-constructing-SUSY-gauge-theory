import SectorGap.FitScale
import SectorGap.FitHelly

/-!
# Finite simultaneous tests for the two expansions

The subtracted number is always the A expectation. The spectator,
pair with spectator and the fitted single field use the same law.
All rows in a finite family share their one vector of coefficients,
even when they have different centers, spectators or laws.
-/

noncomputable section
namespace SectorGap.Fit
open Filter Topology GoT LatticeGap.Xi Handoff

abbrev Words (L : Type) := Law → Word L → ℂ

variable {L : Type} {d : ℝ} {k : ℕ}

/-- The A pair appears in both laws. -/
def data (F : Words L) (v w : L) (x : Fin k → L)
    (s : Scene L d) (h₁ h₂ e : Test) : Row k :=
  (F s.law ((v,h₁) :: (w,h₂) :: s.l) - F .A [(v,h₁),(w,h₂)] * F s.law s.l,
    fun i => F s.law ((x i,e) :: s.l))

def Limits (d : ℝ) (f : stage → Words L) (F : Words L) : Prop :=
  ∀ g l, Law.sep d (tests l) g → Tendsto (fun a => f a g l) tails (𝓝 (F g l))

theorem Limits.data_tendsto {f : stage → Words L} {F : Words L} (lim : Limits d f F)
    (v w : L) (x : Fin k → L) (s : Scene L d) (h₁ h₂ e : Test)
    (ok : ReadyAt s h₁ h₂ e) :
    Tendsto (fun a => data (f a) v w x s h₁ h₂ e) tails (𝓝 (data F v w x s h₁ h₂ e)) := by
  have pair := lim s.law ((v,h₁) :: (w,h₂) :: s.l) ok.pair
  have unit := lim .A [(v,h₁),(w,h₂)] ok.pairA
  have single : Tendsto (fun a i => f a s.law ((x i,e) :: s.l)) tails
      (𝓝 fun i => F s.law ((x i,e) :: s.l)) :=
    tendsto_pi_nhds.mpr fun i => lim s.law ((x i,e) :: s.l) ok.field
  exact (pair.sub (unit.mul (lim s.law s.l s.sep))).prodMk_nhds single

abbrev Live (p : Profiles) (r : ℕ → ℝ) (start : Scene L d → ℕ) (j : ℕ) :=
  Active L d p (r j) (fun s => start s ≤ j)

def Rows (d : ℝ) (f : stage → Words L) (r rate : ℕ → ℝ)
    (p : Profiles) (v w : L) (x : Fin k → L) : Prop :=
  ∃ (R : ℕ → ℝ) (C : Scene L d → ℝ) (start : Scene L d → ℕ),
    (∀ j, 0 ≤ R j) ∧ ∀ j, Tests (R j)
      (fun u : Live p r start j => C u.s * rate j)
      (fun a u => data (f a) v w x u.s u.h₁ u.h₂ u.e)

def Estimate (d : ℝ) (F : Words L) (r rate : ℕ → ℝ)
    (p : Profiles) (v w : L) (x : Fin k → L) (c : ℕ → Coeff k) : Prop :=
  ∀ s : Scene L d, ∃ C : ℝ, ∀ᶠ j in atTop, ∀ z ∈ s.K, ∀ h₁ h₂ e : Test,
    Scaled (r j) z p.χ₁ h₁ → Scaled (r j) z p.χ₂ h₂ → Scaled (r j) z p.ψ e →
    error (data F v w x s h₁ h₂ e) (c j) ≤ C * rate j

theorem fixed_scale {f : stage → Words L} {F : Words L} (lim : Limits d f F)
    (p : Profiles) (r rate : ℕ → ℝ) (v w : L) (x : Fin k → L)
    (C : Scene L d → ℝ) (start : Scene L d → ℕ) (j : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    Tests R (fun u : Live p r start j => C u.s * rate j)
      (fun a u => data (f a) v w x u.s u.h₁ u.h₂ u.e) ↔
      ∃ c ∈ Metric.closedBall (0 : Coeff k) R, ∀ u : Live p r start j,
        error (data F v w x u.s u.h₁ u.h₂ u.e) c ≤ C u.s * rate j := by
  apply all_iff hR
  exact tendsto_pi_nhds.mpr fun u => lim.data_tendsto v w x u.s u.h₁ u.h₂ u.e u.safe

#print axioms SectorGap.Fit.Limits.data_tendsto
#print axioms SectorGap.Fit.fixed_scale
end SectorGap.Fit
