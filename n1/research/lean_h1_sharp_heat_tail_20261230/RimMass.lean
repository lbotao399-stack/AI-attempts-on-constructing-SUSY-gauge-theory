import RimClaim

/-!
# Normalization and the vacuum test in physical variables
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ENNReal
namespace GoT.SlowEdge
variable {T : Theory}

theorem mass {x : T.H} {ν} (hx : Energy.Law T x ν) :
    (ν univ).toReal = ‖x‖^2 := by
  haveI := hx.1
  have q := congrArg Complex.re (hx.2 0)
  have h := T.U.trans_add 0 0 x
  rw [add_zero] at h
  have t0 := ((T.U.trans 0).injective h).symm
  have z : (EuclideanSpace.single 0 (0:ℝ) : E4) = 0 := by ext i; simp [EuclideanSpace.single_apply]
  rw [z,t0] at q
  simpa [Measure.real,inner_self_eq_norm_sq_to_K,← Complex.ofReal_pow] using q.symm

theorem pin {x : T.H} {ν : Measure ℝ} (s : SYM T) (l : Energy.Law T x ν)
    (a : Energy.EnergySupport) : ν {0} = 0 ↔ ⟪(T.Ω : T.H), x⟫_ℂ = 0 := by
  obtain ⟨_,_,_,_,b,_⟩ := a T s
  rw [b x ν l, ENNReal.ofReal_eq_zero]
  simp

#print axioms GoT.SlowEdge.mass
#print axioms GoT.SlowEdge.pin
end GoT.SlowEdge
