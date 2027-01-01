import ChargeLimit.Periodic.Disk

/-! Uniform fourth-order bound per charged root. The factor N⁸ comes from the dimension and the inverse analytic radius. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.WindowBound

open Matrix
open Screening (mesh mesh_pos)
open RealWave (energy waves)
open Probe (faceCap)
variable {N : ℕ+} {h m n K L r t : ℝ} {i j : Fin 4} {c : Root} {s : Bool}

def entry (N : ℕ+) (i j : Fin 4) (m : ℝ) (s : Bool) (c : Root) (t : ℝ) :=
  let f := Secant.shape N j s
  let h := mesh N*m
  Real.log ‖(RealWave.Q f i c h t).det / (RealWave.Q f i c h 0).det‖ / 2 -
  Real.log ‖(RealWave.G f i c h t).det / (RealWave.G f i c h 0).det‖

def rootCap (m : ℝ) := 6 * (4 * unitPrice m)^4

lemma root_price (N : ℕ+) (m : ℝ) :
    (2*(4*(N.val:ℝ)^4)) * (2/(disk N m/2))^4 / 2 +
    (2*(N.val:ℝ)^4) * (2/(disk N m/2))^4 =
      rootCap m * N.val^8 := by
  simp only [disk,rootCap,div_eq_mul_inv,_root_.mul_inv_rev,_root_.inv_inv]
  ring

lemma fourth_entry (N : ℕ+) (i j : Fin 4) (hm : 0 < m) (s : Bool) (c : Root) :
    Fourth (entry N i j m s c) (disk N m / 2) (rootCap m * N.val^8) := by
  let p : Probe := ⟨N,i,j,c,s⟩
  obtain ⟨ha,hb,_⟩ := zero_free p hm
  have he := hb.fourth.half.sub ha.fourth
  have H : (0:ℂ) = ((0:ℝ):ℂ) := Complex.ofReal_zero.symm
  have hg : p.G (p.mass m) 0 = RealWave.G (Secant.shape N j s) i c (mesh N*m) 0 := by
    rw [H,p.G_eq]; rfl
  have hq : p.Q (p.mass m) 0 = RealWave.Q (Secant.shape N j s) i c (mesh N*m) 0 := by
    rw [H,p.Q_eq]; rfl
  simp only [relative,hg,hq,p.G_eq,p.Q_eq] at he
  rw [← root_price]
  exact he

end ChargeLimit.VectorLoop.WindowBound
