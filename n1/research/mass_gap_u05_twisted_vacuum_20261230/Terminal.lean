import TwistedVacuum.Scalars
import TwistedVacuum.Normalization

/-! Terminal evaluation includes the bra. It needs only bounds on the two actual arrays. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
open scoped BigOperators
variable {X : ℕ → ℕ → Type} [∀ s N, PseudoMetricSpace (X s N)]
variable {q : Scale}
variable {a b p r : Arrays X}

def Stable (p r : Arrays X) (d e : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ N in atTop, |d N - e N| ≤ C * dist (p 0 N) (r 0 N)

theorem Stable.limit {d e : ℕ → ℝ} (h : Stable p r d e) (hc : Close p r) :
    Tendsto (fun N => d N - e N) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := h
  rw [tendsto_zero_iff_abs_tendsto_zero]
  have hm := (hc 0).const_mul C
  rw [mul_zero] at hm
  exact squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) hC hm

def normalized (w Z : ℕ → ℝ) (N : ℕ) : ℝ := Real.exp (-w N) * Z N

def withShift (w x Z : ℕ → ℝ) (N : ℕ) : ℝ := Real.exp (-(w N + x N)) * Z N

theorem restore (w x Z : ℕ → ℝ) (N : ℕ) :
    Real.exp (x N) * withShift w x Z N = normalized w Z N := by
  rw [withShift,normalized,← mul_assoc,← Real.exp_add]
  congr 2
  ring

theorem remove_shift {w v Z Y : ℕ → ℝ} (e : Extraction q X)
    (ha : Close a b) (hp : SeamBound q a p) (hr : SeamBound q b r) (hs : CommonStep q p r)
    (ht : Stable p r (withShift w (e.sum a p) Z) (withShift v (e.sum b r) Y))
    (hb : ∃ T, ∀ᶠ N in atTop, |withShift v (e.sum b r) Y N| ≤ T) :
    Tendsto (fun N => normalized w Z N - normalized v Y N) atTop (𝓝 0) := by
  obtain ⟨T,hT⟩ := hb
  have hx : ∀ᶠ N in atTop, e.sum a p N ≤ ∑' s, q.cap s :=
    Eventually.of_forall fun N => (le_abs_self _).trans (e.uniform hp N)
  have hu := normalize_limit hx hT (e.limit ha hp hr hs)
    (ht.limit (magnetic_close ha hp hr hs))
  simpa only [restore] using hu

#print axioms TwistedVacuum.Stable
#print axioms TwistedVacuum.Stable.limit
#print axioms TwistedVacuum.normalized
#print axioms TwistedVacuum.withShift
#print axioms TwistedVacuum.restore
#print axioms TwistedVacuum.remove_shift

end TwistedVacuum
end
