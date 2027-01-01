import SectorGap.DipoleEstimate
import SectorGap.DipolePrice

/-!
# Removing the regulator at fixed positive ridge parameter

The maximum at zero protects the denominators for nonpositive
finite approximants. It does not affect the limiting column norms.
-/

noncomputable section
open scoped Topology ComplexConjugate
open Filter GoT LatticeGap LatticeDag.FieldNodes
namespace SectorGap.Dipole

variable {α ι : Type} [Fintype ι] {F : Filter α} {K : Form} {g : α → Form}

theorem loss_limit (h : Tendsto g F (𝓝 K)) (u v : ι → Label) {z : α → ℂ} {a : ℂ}
    (hz : Tendsto z F (𝓝 a)) :
    Tendsto (fun i => loss (g i) u v (z i)) F (𝓝 (loss K u v a)) := by
  have hc : Tendsto (fun i => conj (z i)) F (𝓝 (conj a)) := (continuous_star.tendsto _).comp hz
  have cr := (Complex.continuous_re.tendsto _).comp (hc.mul (cross_limit h u v))
  have ns := (Complex.continuous_normSq.tendsto _).comp hz
  exact ((total_limit h u).sub (cr.const_mul 2)).add (ns.mul (total_limit h v))

theorem weight_limit (h : Tendsto g F (𝓝 K)) (v : ι → Label) {d : α → ℝ} {δ : ℝ}
    (hd : Tendsto d F (𝓝 δ)) :
    Tendsto (fun i => weight (g i) v (d i)) F (𝓝 (weight K v δ)) :=
  (tendsto_const_nhds.max (total_limit h v)).add hd

theorem real_limit (h : Tendsto g F (𝓝 K)) (u v : ι → Label) {d : α → ℝ} {δ : ℝ}
    (hd : Tendsto d F (𝓝 δ)) (p : weight K v δ ≠ 0) :
    Tendsto (fun i => realFit (g i) u v (d i)) F (𝓝 (realFit K u v δ)) :=
  ((Complex.continuous_re.tendsto _).comp (cross_limit h u v)).div (weight_limit h v hd) p

theorem complex_limit (h : Tendsto g F (𝓝 K)) (u v : ι → Label) {d : α → ℝ} {δ : ℝ}
    (hd : Tendsto d F (𝓝 δ)) (p : weight K v δ ≠ 0) :
    Tendsto (fun i => complexFit (g i) u v (d i)) F (𝓝 (complexFit K u v δ)) :=
  (cross_limit h u v).div ((Complex.continuous_ofReal.tendsto _).comp (weight_limit h v hd))
    (Complex.ofReal_ne_zero.mpr p)

theorem estimate_limit (h : Tendsto g F (𝓝 K)) (o : Ops) (n : Names) {δ : ℝ} (p : 0 < δ) :
    Tendsto (fun i => estimate o n (g i) δ) F (𝓝 (estimate o n K δ)) := by
  have w {J : Type} [Fintype J] (v : J → Label) : weight K v δ ≠ 0 :=
    (add_pos_of_nonneg_of_pos (le_max_left 0 _) p).ne'
  have a := real_limit h (stressTarget n) (stressColumn o n) tendsto_const_nhds (w _)
  have z := complex_limit h (traceTarget n) (traceColumn n) tendsto_const_nhds (w _)
  exact ((total_limit h (fixed o n)).add
    (loss_limit h _ _ ((Complex.continuous_ofReal.tendsto _).comp a))).add (loss_limit h _ _ z)

end SectorGap.Dipole

#print axioms SectorGap.Dipole.loss_limit
#print axioms SectorGap.Dipole.weight_limit
#print axioms SectorGap.Dipole.real_limit
#print axioms SectorGap.Dipole.complex_limit
#print axioms SectorGap.Dipole.estimate_limit
