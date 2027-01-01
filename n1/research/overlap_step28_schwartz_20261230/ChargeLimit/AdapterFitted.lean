import ChargeLimit.AdapterSign
import ChargeLimit.AdapterSpin
import ChargeLimit.PushFitted

/-! Exact identity for the running coefficients. Separate the signed form correction before any tree expansion. -/
noncomputable section
open Paper Matrix
open scoped Topology
namespace ChargeLimit.Adapter
open Equation (Edge Mark flow spot turn score coarse)
variable {N : ℕ+} {x : Lattice N} {i : Fin 4} {a : Fin 3}
  {U : GaugeField (N*2)} {β : ℝ} {c : SU2 → ℝ}

variable {G : ℕ → Cube.Normalizer} {b : Mixing.Runs}

/-- The correction is kept as a full insertion, without projecting
its Wick image or assuming it is small. -/
theorem mix (hb : β ≠ 0) (hc : IsCutoff c) (x : Lattice N) (α : Fin 4)
    (h : Regular (fermionLinks U)) (u v : ℂ) :
    (4/(β:ℂ)) • (Equation.response u v β hc x α U - u • correction x α U) =
      (2*u) • schedule β hc x α U +
        (-v) • spin (physical U x) (Center.operator U) x α := by
  rw [Equation.response,Equation.mix,add_sub_right_comm,← smul_sub,smul_add,
    smul_comm _ u,normalized,smul_comm _ v,spin_normalized hb _ _ h,smul_smul,
    mul_comm u,smul_neg,neg_smul]

/-- The literal choice of coefficients yields λ(X−qY) with X using
four times the old fine curvature and Y using the positive Ward score. -/
theorem fitted (hb : β ≠ 0) (hc : IsCutoff c) (x : Lattice N) (α : Fin 4)
    (h : Regular (fermionLinks U)) (G : ℕ → Cube.Normalizer) (b : Mixing.Runs) (n : ℕ) :
    (4/(β:ℂ)) • (Equation.response (Push.linkFactor G b α n) (Push.spinFactor G b α n)
        β hc x α U - Push.linkFactor G b α n • correction x α U) =
      Mixing.scale G b α n •
        (spin ((4:ℂ) • physical U x) (Center.operator U) x α -
          (b (Cube.side α) n).q • schedule β hc x α U) := by
  rw [mix hb hc x α h,Push.linkFactor,Push.spinFactor,spin_scale,smul_sub,smul_smul,
    smul_smul,add_comm,sub_eq_add_neg,← neg_smul]
  congr 2 <;> ring

end ChargeLimit.Adapter
