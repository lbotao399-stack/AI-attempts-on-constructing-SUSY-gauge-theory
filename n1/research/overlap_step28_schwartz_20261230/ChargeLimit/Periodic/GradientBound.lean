import ChargeLimit.Periodic.WilsonBound

/-! The charged nearest-neighbour difference remains uniformly bounded after complexification. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.WindowBound

open Matrix
open FiniteDet (momentum slot)
open Screening (mesh mesh_pos)
open Infrared (z)
variable {N : ℕ+} {h m n K : ℝ} {u v w : Space} {x y : Lattice N}
  {i j a b : Fin 4} {c : Root} {s : Bool} {t : ℂ}
open RealWave (Pair)
open FiniteDet (flat move translate)
open scoped ComplexConjugate
open FlatGauge (block Uop F B scale χ)
open FiniteDet (coeff signal)
variable {a₁ a₂ b₁ b₂ d e g k : Fin 4} {α β γ δ X Y U V Z : ℂ}
namespace Probe
variable (p : Probe)

def connection (t : ℂ) (a : Fin 4) (x : Lattice p.N) :=
  Complex.exp ((charge p.c:ℂ)*Complex.I * ((p.posMode t x + p.negMode t x)*inc a p.i))

lemma connection_bound (ht : ‖t‖ ≤ 1) (a : Fin 4) :
    ‖Uop (p.connection t a)‖ ≤ Real.exp 4 := by
  refine op_norm (Real.exp_pos _).le fun x => exp_bound ?_
  obtain ⟨hp,hn⟩ := p.mode_norm ht x
  have h₁ : ‖(charge p.c:ℂ) * Complex.I‖ ≤ 2 := by simpa using charge_norm p.c
  have h₂ := (norm_mul_le _ _).trans (mul_le_mul
    ((norm_add_le _ _).trans (add_le_add hp hn)) (inc_norm a p.i)
    (norm_nonneg _) (by norm_num))
  exact ((norm_mul_le _ _).trans (mul_le_mul h₁ h₂ (norm_nonneg _) (by norm_num))).trans_eq
    (by norm_num)

lemma block_R (t : ℂ) (a : Fin 4) (b : Sc) :
    block (p.R t) a b = 1 - Uop (p.connection t a) *
      diagonal (fun k => z 1 (momentum k) a) := by
  ext k l
  rw [Matrix.sub_apply,one_apply,mul_diagonal,op_entry,Finset.sum_mul,← FiniteDet.coeff_sum,
    ← Finset.sum_sub_distrib]
  simp only [block,R,RealWave.forward,RealWave.extend,of_apply,FiniteDet.gradPiece,neighbor,
    connection,negMode,posMode,freq,mul_sub,mul_one,mul_assoc]

def gradientCap := 4 * (1 + Real.exp 4)

lemma gradientCap_pos : 0 < gradientCap := by unfold gradientCap; positivity

theorem R_bound (ht : ‖t‖ ≤ 1) : ‖p.R t‖ ≤ gradientCap := by
  have he (a : Fin 4) (b : Sc) : ‖block (p.R t) a b‖ ≤ 1 + Real.exp 4 := by
    rw [block_R]
    refine (norm_sub_le _ _).trans (add_le_add (le_of_eq norm_one) ?_)
    refine (l2_opNorm_mul _ _).trans ?_
    rw [l2_opNorm_diagonal]
    refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (p.connection_bound ht a)
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k => (link_norm _ _).le
  exact (blocks_bound he).trans_eq (by simp [gradientCap,Sc])

end Probe

end ChargeLimit.VectorLoop.WindowBound
