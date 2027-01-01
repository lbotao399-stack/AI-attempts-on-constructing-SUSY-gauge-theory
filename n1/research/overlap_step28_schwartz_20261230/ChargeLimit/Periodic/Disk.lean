import ChargeLimit.Periodic.Quadratic
import ChargeLimit.Periodic.Recover

/-! A uniform disk for both finite determinants and its restriction to the exact real profiles. -/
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

def unitPrice (m : ℝ) := Probe.price m (faceCap m)
def disk (N : ℕ+) (m : ℝ) := (unitPrice m * N.val)⁻¹

lemma unitPrice_pos (m : ℝ) : 0 < unitPrice m := Probe.price_pos _ _
lemma disk_pos (N : ℕ+) (m : ℝ) : 0 < disk N m :=
  inv_pos.mpr (mul_pos (unitPrice_pos m) (by positivity))

lemma Probe.G_eq (p : Probe) (h t : ℝ) :
    p.G h t = RealWave.G (Secant.shape p.N p.j p.s) p.i p.c h t := by
  rw [Probe.G,p.real_axis,RealWave.scalar_eq,RealWave.first,Secant.shape]

lemma Probe.Q_eq (p : Probe) (h t : ℝ) :
    p.Q h t = RealWave.Q (Secant.shape p.N p.j p.s) p.i p.c h t := by
  rw [Probe.Q,p.real_axis,RealWave.tensor_eq,RealWave.first,Secant.shape]

theorem zero_free (p : Probe) (hm : 0 < m) :
    SafeDisk (relative (p.G (p.mass m))) (disk p.N m) (p.length^4) ∧
    SafeDisk (relative (p.Q (p.mass m))) (disk p.N m) (4*p.length^4) ∧
    ∀ z ∈ ball (0:ℂ) (disk p.N m),
      (p.G (p.mass m) z).det ≠ 0 ∧ (p.Q (p.mass m) z).det ≠ 0 := by
  obtain ⟨ha,hb⟩ := p.transfer_G hm (faceCap m)
  obtain ⟨hc,hd⟩ := p.transfer_Q hm (p.stable_H hm)
  exact ⟨ha,hc,fun z hz => ⟨hb z hz,hd z hz⟩⟩

theorem regular (i j : Fin 4) (hm : 0 < m) (ht : |t| < disk N m) :
    Secant.live N i j (mesh N*m) t := by
  intro s c
  let p : Probe := ⟨N,i,j,c,s⟩
  have he := (zero_free p hm).2.2 t (by simpa using ht)
  rw [p.G_eq,p.Q_eq] at he
  exact he

end ChargeLimit.VectorLoop.WindowBound
