import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Tactic

/-! Exact original OA Lemma2 (5),(7a) to TwistBound finite real inequality.
Both normalized auxiliary vacua retain the SAME actual A scalar. -/
noncomputable section
namespace B7ActualOldWinding
open Filter Topology

theorem actual_twist_numeric (A P:ℕ→ℝ)(At Pt:ℕ→ℂ)
    (hA:∀N,0≤A N)
    (hAux:∀N,‖Pt N‖≤‖At N‖)
    (hAerr:Tendsto (fun N=>‖(A N:ℂ)-At N‖) atTop (𝓝 0))
    (hPerr:Tendsto (fun N=>‖(P N:ℂ)-Pt N‖) atTop (𝓝 0)):
    ∀ε>0,∀ᶠ N in atTop,P N≤A N+ε:=by
  intro ε hε
  have hsum:=hAerr.add hPerr
  have hsum':Tendsto (fun N=>‖(A N:ℂ)-At N‖+‖(P N:ℂ)-Pt N‖) atTop (𝓝 0):=by simpa using hsum
  filter_upwards [hsum'.eventually_lt_const hε] with N hN
  have h1:‖(P N:ℂ)‖≤‖(P N:ℂ)-Pt N‖+‖Pt N‖:=by
    simpa using norm_add_le ((P N:ℂ)-Pt N) (Pt N)
  have h2:‖At N‖≤‖At N-(A N:ℂ)‖+‖(A N:ℂ)‖:=by
    simpa using norm_add_le (At N-(A N:ℂ)) (A N:ℂ)
  rw [norm_sub_rev,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hA N)] at h2
  calc
    P N≤‖(P N:ℂ)‖:=by simpa using (Complex.re_le_norm (P N:ℂ))
    _≤‖(P N:ℂ)-Pt N‖+‖Pt N‖:=h1
    _≤‖(P N:ℂ)-Pt N‖+‖At N‖:=add_le_add (le_refl _) (hAux N)
    _≤‖(P N:ℂ)-Pt N‖+(‖(A N:ℂ)-At N‖+A N):=add_le_add (le_refl _) h2
    _≤A N+ε:=by linarith

end B7ActualOldWinding
