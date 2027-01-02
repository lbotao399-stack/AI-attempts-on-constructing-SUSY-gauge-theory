import Su2Construction.Gauge

/-! The four rooted clover leaves and the two actual microscopic rows.
The trace calculation follows PairedWords.GaugeCurvature, now in the
untwisted frame acting on every ordered coefficient. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace XuGap.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01

set_option maxHeartbeats 900000
set_option maxRecDepth 4000
open OriginalMeasure

open SeaRoots ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualU1WilsonFrameU01 ActualU1BlockShiftU01

variable {n : ℕ} [NeZero n] (g : Frames n) (U : Config n)

theorem forward_back (x : Site n) (μ : Fin 4) : advance (retreat x μ) μ = x := by
  fin_cases μ <;> simp [retreat,advance]

theorem move_back (x : Site n) (s : Step) : move (move x s) (s.1,!s.2) = x := by
  rcases s with ⟨μ,_|_⟩ <;> simp [move,forward_back,retreat_advance]

theorem moves_commute (x : Site n) (s t : Step) :
    move (move x s) t = move (move x t) s := by
  rcases s with ⟨μ,_|_⟩ <;> rcases t with ⟨ν,_|_⟩ <;>
    fin_cases μ <;> fin_cases ν <;> simp [move,advance,retreat]

theorem closed_leaf (x : Site n) (ρ σ : Fin 4) (i : Fin 4) :
    (cloverLeaves ρ σ i).foldl move x = x := by
  have h (s t : Step) : move (move (move (move x s) t) (s.1,!s.2)) (t.1,!t.2) = x := by
    rw [moves_commute _ t (s.1,!s.2),move_back,move_back]
  fin_cases i
  · exact h (ρ,true) (σ,true)
  · exact h (σ,true) (ρ,false)
  · exact h (ρ,false) (σ,false)
  · exact h (σ,false) (ρ,true)

theorem edge_transport (x : Site n) (s : Step) :
    edge (SeaRoots.gauge g U) x s =
      fundamental (g x) * edge U x s * star (fundamental (g (move x s))) := by
  rcases s with ⟨μ,_|_⟩ <;> simp [edge,move,SeaRoots.gauge,fund_mul,fund_inv,
    star_mul,forward_back,mul_assoc]

theorem path_transport (x : Site n) (p : List Step) :
    holonomy (SeaRoots.gauge g U) x p =
      fundamental (g x) * holonomy U x p * star (fundamental (g (p.foldl move x))) := by
  induction p generalizing x with
  | nil => simp [holonomy,fund_unitaryR]
  | cons s p ih =>
    rw [holonomy,edge_transport,ih,holonomy,List.foldl_cons]
    have c (u : SU2) (M : Mat2) : star (fundamental u) * (fundamental u * M) = M := by
      rw [← mul_assoc,fund_unitaryL,one_mul]
    simp only [mul_assoc,c]

theorem clover_transport (x : Site n) (ρ σ : Fin 4) :
    clover (SeaRoots.gauge g U) x ρ σ =
      fundamental (g x) * clover U x ρ σ * star (fundamental (g x)) := by
  simp only [clover,path_transport,closed_leaf,star_mul,star_star,mul_smul_comm,smul_mul_assoc,
    Finset.sum_mul,Finset.mul_sum,mul_sub,sub_mul,mul_assoc]

theorem generator_transport (u : SU2) (i : Fin 3) :
    star (fundamental u) * physicalGenerator i * fundamental u =
      ∑ j, adMatrix u i j • physicalGenerator j := by
  have h := adjoint_expand u⁻¹ i
  change _ = ∑ j, adMatrix u⁻¹ j i • colorBasis j at h
  have e (j : Fin 3) : star (adMatrix u i j) = adMatrix u i j := Complex.conj_ofReal _
  simp only [fund_inv,star_star,adjoint_inverse,Matrix.star_apply,e] at h
  simp only [physicalGenerator,mul_smul_comm,smul_mul_assoc,h,Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _

theorem curvature_transport (x : Site n) (ρ σ : Fin 4) (i : Fin 3) :
    (curvatureCoord (SeaRoots.gauge g U) x ρ σ i : ℂ) =
      ∑ j, adMatrix (g x) i j * (curvatureCoord U x ρ σ j : ℂ) := by
  have h (u : SU2) (M : Mat2) : traceReal
      (physicalGenerator i * (fundamental u * M * star (fundamental u))) =
      ∑ j, adjColor u i j * traceReal (physicalGenerator j * M) := by
    rw [traceReal,← mul_assoc,Matrix.trace_mul_comm,← mul_assoc,← mul_assoc,generator_transport]
    simp only [Finset.sum_mul,smul_mul_assoc,Matrix.trace_sum,Matrix.trace_smul,
      Complex.re_sum,adMatrix,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero,traceReal]
  simp only [curvatureCoord,clover_transport,h,Finset.mul_sum,Complex.ofReal_sum,
    Complex.ofReal_mul,adMatrix]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem spin_transport (x : Site n) (i : Fin 3) :
    curvatureSpin (SeaRoots.gauge g U) x i =
      ∑ j, adMatrix (g x) i j • curvatureSpin U x j := by
  simp only [curvatureSpin,curvature_transport,Finset.sum_smul,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm (f := fun j ρ => ∑ σ,
    (adMatrix (g x) i j * ((1/2:ℂ) * (curvatureCoord U x ρ σ j : ℂ))) • gammaBivector ρ σ)]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun σ _ => by ring_nf

end XuGap.Su2Construction
end
