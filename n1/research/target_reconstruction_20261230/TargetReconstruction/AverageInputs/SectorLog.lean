import TargetReconstruction.AverageInputs.SectorForms
import TargetReconstruction.FluxInputs.LatticeOne
import TargetReconstruction.ScalingClause.Limit

namespace TargetReconstruction.Average
open Complex MeasureTheory Filter Paper
open scoped Topology
noncomputable section
set_option maxHeartbeats 400000

namespace Sector
variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {T : Theory V}
  {f g : Test}

/-- A scalar on the first label multiplies the full two-point integral. -/
theorem seen_scalar (W : Wightman o T) (h : Separated f g) (x y : V) (c : ℂ) :
    seenValue T [(c • x,f),(y,g)] = c * smear T ![f,g] ![x,y] := by
  have hs : ∀ i j : Fin 2, i < j → Separated (![f,g] i) (![f,g] j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact h | contradiction
  have e := (formOf W (by decide) hs).map_update_smul ![x,y] 0 c x
  rw [show Function.update ![x,y] 0 (c • x) = ![c • x,y] by
        funext i; fin_cases i <;> simp,
      show Function.update ![x,y] 0 x = ![x,y] by
        funext i; fin_cases i <;> simp] at e
  rw [seen_two]
  exact e

/-- On bilinears the two time factors are one. -/
theorem full_pair (T : Theory V) (j : (Field → ℂ) →ₗ[ℂ] V) (f g : Test) :
    (T.seen j).schwinger ![.bilinear false,.bilinear true] (fun y => f (y 0) * g (y 1)) =
      smear T ![f,g] ![j (unit (.bilinear false)), j (unit (.bilinear true))] := by
  have e := schwinger T j ![.bilinear false,.bilinear true] ![f,g]
  have eq : (fun i => j (unit (![Field.bilinear false,.bilinear true] i))) =
      ![j (unit (.bilinear false)), j (unit (.bilinear true))] := by
    funext i; fin_cases i <;> rfl
  rw [eq] at e
  simpa [Fin.prod_univ_two, timeFactor] using e

/-- Each one-point integral is a constant times the integral of the test. -/
theorem single (W : Wightman o T) (j : (Field → ℂ) →ₗ[ℂ] V) (b : Bool) :
    ∃ A : ℂ, ∀ f : Test, (T.seen j).schwinger ![.bilinear b] (fun y => f (y 0)) =
      (∫ x, f x) * A := by
  let Ω : T.domain := ⟨T.vacuum, W.vacuum_mem⟩
  let v := j (unit (.bilinear b))
  obtain ⟨A, hA⟩ := Flux.Lattice.exists_onePoint W (Ω := Ω) rfl v
  refine ⟨A, fun f => ?_⟩
  have e : (fun i => j (unit (![Field.bilinear b] i))) = fun _ : Fin 1 => v := by
    funext i; fin_cases i; rfl
  simp only [QuantumTheory.schwinger, Theory.seen, Fin.prod_univ_one, Matrix.cons_val_zero,
    timeFactor, mul_one, e, Flux.Lattice.continued_one W (Ω := Ω) rfl v hA]
  rw [integral_mul_const, Scaling.integral_one]

/-- Dilation multiplies the integral by the fourth power of the scale. -/
theorem scaled_integral {r : ℝ} (hr : 0 < r) {p q : Test} (hq : ∀ x, q (r • x) = p x) :
    (∫ x, q x) = (r : ℂ) ^ 4 * ∫ x, p x := by
  have e : (q : Space → ℂ) = fun x => p (r⁻¹ • x) := by
    funext x; rw [← hq, smul_inv_smul₀ hr.ne']
  rw [e, Scaling.integral_dil hr p, Complex.real_smul, ofReal_pow]

/-- The scaled product of the two one-point functions tends to zero. -/
theorem disconnected (W : Wightman o T) (j : (Field → ℂ) →ₗ[ℂ] V)
    {r : ℕ → ℝ} (hp : ∀ n, 0 < r n) (hr : Tendsto r atTop (𝓝 0))
    {f' g' : ℕ → Test} (hf : ∀ n x, f' n (r n • x) = f x) (hg : ∀ n x, g' n (r n • x) = g x) :
    Tendsto (fun n => (((r n)⁻¹ ^ 2 * Real.log (r n) ^ 2 : ℝ) : ℂ) *
      ((T.seen j).schwinger ![.bilinear false] (fun y => f' n (y 0)) *
       (T.seen j).schwinger ![.bilinear true] (fun y => g' n (y 0)))) atTop (𝓝 0) := by
  obtain ⟨A, hA⟩ := single W j false
  obtain ⟨B, hB⟩ := single W j true
  have hr' : Tendsto r atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨hr, Eventually.of_forall hp⟩
  have z := Scaling.tendsto_rpow_log (a := ((6 : ℕ) : ℝ)) (by norm_num)
  have t := ((continuous_ofReal.tendsto _).comp (z.comp hr')).mul_const
    (((∫ x, f x) * A) * ((∫ x, g x) * B))
  rw [ofReal_zero, zero_mul] at t
  refine t.congr fun n => ?_
  simp only [Function.comp_apply, Real.rpow_natCast, hA, hB, scaled_integral (hp n) (hf n),
    scaled_integral (hp n) (hg n), ofReal_mul, ofReal_pow, ofReal_inv]
  have h : (r n : ℂ) ≠ 0 := ofReal_ne_zero.mpr (hp n).ne'
  field_simp

end Sector

/-- Removing the disconnected term preserves the nonzero logarithmic limit. -/
theorem logarithmNode : LogarithmNode := by
  intro V _ _ o T W _ j r f g f' g' c hp hr h hflip hg0 hf hg hc lim
  refine ⟨r, f, g, f', g', c, hp, hr, h, hflip, hg0, hf, hg, hc, ?_⟩
  have t := lim.sub (Sector.disconnected W j hp hr hf hg)
  rw [sub_zero] at t
  refine t.congr fun n => ?_
  rw [euclideanTwoPoint, mul_sub, Sector.full_pair,
    Sector.seen_scalar W (Wick.dilate_separated (hp n) (hf n) (hg n) h)]

end
end TargetReconstruction.Average
