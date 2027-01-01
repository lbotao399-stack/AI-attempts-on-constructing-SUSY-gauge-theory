import ChargeLimit.GWFinish

/-! The full longitudinal determinants equal their flat values at all amplitudes. Every colour sector is nonsingular at nonzero mass. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.FlatGauge

open Matrix
open Infrared (z)
open FiniteDet (momentum coeff signal)
open Screening (Sites mesh)
open RealWave (R W G Q energy link corners)
variable {N : ℕ+} {i j a b m n p q : Fin 4} {c : Root}
  {k l x y : Lattice N} {h t : ℝ} {f g : Sites N}

theorem Pure.det (hf : Pure f i t g) (c : Root) (h : ℝ) :
    (G f i c h t).det = (G f i c h 0).det ∧
    (Q f i c h t).det = (Q f i c h 0).det :=
  ⟨(hf.ghost c h).det (unitarity c g),(hf.vector c h).det (unitarity c g)⟩

lemma flat (f : Sites N) (i : Fin 4) (c : Root) (hh : h ≠ 0) :
    (G f i c h 0).det ≠ 0 ∧ (Q f i c h 0).det ≠ 0 := by
  have he := (RealWave.regular N i i hh 1).self_of_nhds false c
  simpa only [G,Q,R,W,corners,link,RealWave.angle,mul_zero,Complex.ofReal_zero,zero_mul] using! he

theorem Pure.nonzero (hf : Pure f i t g) (c : Root) (hh : h ≠ 0) :
    (G f i c h t).det ≠ 0 ∧ (Q f i c h t).det ≠ 0 := by
  rw [(hf.det c h).1,(hf.det c h).2]
  exact flat f i c hh

theorem Pure.zero (hf : Pure f i t g) (hh : h ≠ 0) : energy f i h t = 0 := by
  unfold energy
  apply Finset.sum_eq_zero
  intro c _
  obtain ⟨a,b⟩ := hf.det c h
  obtain ⟨d,e⟩ := flat f i c hh
  rw [a,b,div_self d,div_self e,norm_one,Real.log_one,zero_div,sub_zero]

theorem ward (hn : 1 < N.val) (cut : Lattice N) (i : Fin 4) (s : Bool) (t : ℝ) (hh : h ≠ 0) :
    energy (Screening.shape cut i s) i h t = 0 ∧
    gluinoIntegral cut (Tree.lift (Screening.probe i (Screening.shape cut i s)) t) 0 0 =
      gluinoIntegral cut 1 0 0 :=
  ⟨(longitudinal hn cut i s t).zero hh,Screening.pure hn cut i s t⟩

end ChargeLimit.VectorLoop.FlatGauge
