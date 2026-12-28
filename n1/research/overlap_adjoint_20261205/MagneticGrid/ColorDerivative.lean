import ColorModes

/-!
# Reflection of the charged connection and the actual spinor derivative
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Set Matrix
open scoped Matrix.L2OpNorm
open XuGap.NativePTransitions947 XuGap.NativePSU2947
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.ActualFiniteSU2OverlapU01 (Site Config SU2 coord advance fundamental colorBasis)
open XuGap.ActualU1AdjointAlgebraU01
open XuGap.MagneticSpin947 (Spin)
open scoped ComplexConjugate
open XuGap.MagneticMixedDerivatives947 (magneticC cov pD)
open XuGap.MagneticPhysicalSeam947 (phase)
open XuGap.MagneticNegativeFlux947 (negativeC negativePhase)

def colored (a : Fin 3 → ℂ) (f : Vec → Spin) (x : Vec) : Fiber :=
  tint a (f (reflected x))

theorem colored_regular (a : Fin 3 → ℂ) {f : Vec → Spin} (h : ContDiff ℝ 2 f) :
    ContDiff ℝ 2 (colored a f) :=
  ((tint a).restrictScalars ℝ).contDiff.comp (h.comp smooth_reflection)

theorem diagonal_edge (x : Vec) (i : Fin 4) (t : ℝ) :
    edgeRead 0 t x i = diagonalRead (t*edgeAngle x i) := by
  apply link_inj
  simp only [edgeRead,diagonalRead,special_unit,edge]
  simp [chargeEntry,cayley_zero]

theorem colored_parallel {a : Fin 3 → ℂ} {χ : ℝ → ℂ} (l : onLine a χ)
    (f : Vec → Spin) (x : Vec) (i : Fin 4) (t : ℝ) :
    parallel 0 (colored a f) i (x,t) =
      tint a (χ (t*edgeAngle x i) • f (reflected (x+t • e i))) := by
  rw [parallel_actual]
  change fiberAct (edgeRead 0 t x i) _ = _
  rw [diagonal_edge,colored,l]

theorem reflected_move (x : Vec) (i : Fin 4) (t : ℝ) :
    reflected (x+t • e i) = reflected x + t • (if i=2 then -e i else e i) := by
  funext j
  fin_cases i <;> fin_cases j <;>
    simp [reflected,e,Pi.single_apply]
  ring

theorem reflected_derivative {f : Vec → Spin} (h : ContDiff ℝ 2 f) (x : Vec) (i : Fin 4) :
    HasDerivAt (fun t : ℝ => f (reflected (x+t • e i)))
      (if i=2 then -pD i f (reflected x) else pD i f (reflected x)) 0 := by
  let w := if i=2 then -e i else e i
  have b : HasDerivAt (fun t : ℝ => reflected (x+t • e i)) w 0 := by
    simp_rw [reflected_move]
    simpa [w] using ((hasDerivAt_id (0:ℝ)).smul_const w).const_add (reflected x)
  have a := ((h.differentiable (by norm_num)) (reflected (x+(0:ℝ) • e i))).hasFDerivAt.comp_hasDerivAt 0 b
  simpa [w,pD,apply_ite (fderiv ℝ f (reflected x))] using a

def lineDerivative (χ : ℝ → ℂ) (c : Fin 4 → Vec → ℂ) : Prop :=
  χ 0 = 1 ∧ ∀ (x : Vec) (i : Fin 4), HasDerivAt (fun t => χ (t*edgeAngle x i))
    (if i=2 then -c i (reflected x) else c i (reflected x)) 0

theorem positive_derivative : lineDerivative phaseTwice (magneticC 1 2) := by
  refine ⟨by simp [phaseTwice],?_⟩
  intro x i
  have a := (((hasDerivAt_id (0:ℝ)).mul_const (edgeAngle x i)).ofReal_comp.const_mul
    (2*Complex.I)).cexp
  simp only [id_eq,zero_mul,Complex.ofReal_zero,mul_zero,Complex.exp_zero,one_mul] at a
  have q : (if i=2 then -magneticC 1 2 i (reflected x) else magneticC 1 2 i (reflected x)) =
      2*Complex.I*(edgeAngle x i:ℂ) := by
    fin_cases i <;> simp [magneticC,edgeAngle,reflected,e,Pi.single_apply] <;> ring
  rw [q]
  exact a

theorem negative_derivative : lineDerivative (fun t => conj (phaseTwice t)) (negativeC 1 2) := by
  refine ⟨by simp [positive_derivative.1],?_⟩
  intro x i
  have a := Complex.conjCLE.hasFDerivAt.comp_hasDerivAt 0 (positive_derivative.2 x i)
  by_cases h : i=2 <;> simpa [negativeC,h] using a

theorem colored_derivative {a : Fin 3 → ℂ} {χ : ℝ → ℂ} {c : Fin 4 → Vec → ℂ}
    (l : onLine a χ) (d : lineDerivative χ c) {f : Vec → Spin} (h : ContDiff ℝ 2 f)
    (x : Vec) (i : Fin 4) :
    covariant 0 (colored a f) i x =
      tint a (if i=2 then -cov c i f (reflected x) else cov c i f (reflected x)) := by
  have b := (d.2 x i).smul (reflected_derivative h x i)
  have m := ((tint a).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 b
  have r := parallel_derivative 0 (colored_regular a h) i x
  simp_rw [colored_parallel l] at r
  have u := r.unique m
  by_cases q : i=2 <;> simpa [q, cov,d.1,add_comm,neg_add] using u

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.colored_regular
#print axioms XuGap.MagneticGrid.diagonal_edge
#print axioms XuGap.MagneticGrid.colored_parallel
#print axioms XuGap.MagneticGrid.reflected_move
#print axioms XuGap.MagneticGrid.reflected_derivative
#print axioms XuGap.MagneticGrid.positive_derivative
#print axioms XuGap.MagneticGrid.negative_derivative
#print axioms XuGap.MagneticGrid.colored_derivative
