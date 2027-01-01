import ChargeLimit.Periodic.Analytic

/-! Holomorphic dependence throughout the complex plane up to the first ghost singularity. -/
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
namespace Probe
variable (p : Probe)

theorem gradient (t : ℂ) : Hol p.R t := by
  intro a b
  simp only [R,line,RealWave.forward,RealWave.extend,of_apply,FiniteDet.gradPiece,neighbor]
  fun_prop

theorem reversed (t : ℂ) : Hol p.L t := by
  intro a b
  simp only [L,line,RealWave.backward,RealWave.forward,RealWave.reflect,RealWave.extend,
    conjTranspose_apply,of_apply,FiniteDet.gradPiece,neighbor,Complex.star_def,map_sum,map_mul,
    map_sub,map_add,← Complex.exp_conj,starRingEnd_self_apply]
  fun_prop

theorem face (t : ℂ) : Hol p.W t := by
  intro a b
  simp only [W,line,RealWave.wilsonOp,RealWave.extend,Matrix.of_apply,FiniteDet.wilsonPiece,
    entry_eq,entry,faces,kernel,multiplier,VectorLoop.wave,factor]
  fun_prop

lemma ghost (h : ℝ) (t : ℂ) : Hol (p.G h) t :=
  ((p.reversed t).mul (p.gradient t)).add (Hol.const _)

lemma copies_hol {N : ℕ+} {U : ℂ → Mat (Lattice N × Sc) (Lattice N × Sc)}
    (ht : Hol U t) : Hol (fun z => FiniteDet.copies (U z)) t := by
  intro a b
  simp only [FiniteDet.copies,of_apply]
  split
  · exact ht _ _
  exact differentiableAt_const _

lemma vector (hu : IsUnit (p.G h t).det) : Hol (p.Q h) t := by
  have ht : Hol (p.T h) t := ((p.ghost h t).inv hu).scale _
  have h₁ := Hol.const (t:=t) (1 : Mat (Lattice p.N × Sc) (Lattice p.N × Sc))
  have h₂ := ht.mul ht
  have h₃ := h₂.mul ht
  have hs := ((h₁.add ht).add h₂).add h₃
  exact (p.face t).add
    (((((p.gradient t).mul hs).mul hs).mul (p.reversed t)).add ((copies_hol h₃).scale _))

lemma R_disk : UniformDisk p.R gradientCap :=
  ⟨fun t _ => (p.gradient t).op.differentiableWithinAt,fun _ ht => p.R_bound ht.le⟩

lemma W_disk : UniformDisk p.W wilsonCap :=
  ⟨fun t _ => (p.face t).op.differentiableWithinAt,fun _ ht => p.W_bound ht.le⟩

end Probe

end ChargeLimit.VectorLoop.WindowBound
