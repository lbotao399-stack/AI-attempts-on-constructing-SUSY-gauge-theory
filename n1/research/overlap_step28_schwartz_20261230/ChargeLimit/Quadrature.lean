import ChargeLimit.ShortMean

/-! A sector-independent finite sum for every integrated translation.
The weights are integrals of a scalar test on the atoms of a fixed
simple function. Convergence uses unitarity only for domination. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace ChargeLimit.GNS
open Physical Ordered Realization

def nodes : ℕ → SimpleFunc X X :=
  (show StronglyMeasurable (fun x : X => x) from stronglyMeasurable_id).approx

lemma nodes_tend (x : X) : Tendsto (fun n => nodes n x) atTop (𝓝 x) :=
  (show StronglyMeasurable (fun x : X => x) from stronglyMeasurable_id).tendsto_approx x

def quadrature (f : Test) (v : Formal) (n : ℕ) :=
  ∑ a ∈ (nodes n).range, (∫ x in (nodes n) ⁻¹' {a}, f x) • motion a 1 v

lemma compact_quadrature (f : Test) {v : Formal} (hv : v ∈ compactSums) (n : ℕ) :
    quadrature f v n ∈ compactSums :=
  compactSums.sum_mem fun a _ => compactSums.smul_mem _ (compact_motion a _ hv)

lemma short_quadrature (f : Test) {v : Formal} {k : ℕ} (hv : v ∈ short k) (n : ℕ) :
    quadrature f v n ∈ short k :=
  (short k).sum_mem fun a _ => (short k).smul_mem _ (short_shift a hv)

lemma simple_sum {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (p : SimpleFunc X X) (f : Test) (g : X → H) :
    (∑ a ∈ p.range, (∫ x in p ⁻¹' {a}, f x) • g a) = ∫ x, f x • g (p x) := by
  classical
  let F (a x : X) := (p ⁻¹' {a}).indicator f x • g a
  have he (a : X) : (∫ x in p ⁻¹' {a}, f x) • g a = ∫ x, F a x := by
    rw [← integral_indicator (p.measurableSet_fiber a),← integral_smul_const]
  have hi (a : X) : Integrable (F a) :=
    (f.integrable.indicator (p.measurableSet_fiber a)).smul_const _
  simp_rw [he]
  rw [← integral_finsetSum p.range (fun a _ => hi a)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [Finset.sum_eq_single_of_mem (p x) (p.mem_range_self x)]
  · simp [F]
  · intro a _ ha
    simp [F,Set.indicator_of_notMem (show x ∉ p ⁻¹' {a} from Ne.symm ha)]

variable {T : QuantumTheory} (W : SectorBase T)

theorem quadrature_tend (f : Test) (v : Formal) :
    Tendsto (fun n => evaluation (kinBase W) (quadrature f v n)) atTop
      (𝓝 ((translations W).smear f (evaluation (kinBase W) v))) := by
  let u := evaluation (kinBase W) v
  let g (x : X) := (translations W).U x u
  have hc : Continuous g := (translations W).cont u
  have he (n : ℕ) : evaluation (kinBase W) (quadrature f v n) =
      ∫ x, f x • g (nodes n x) := by
    simp only [quadrature,map_sum,map_smul,Realization.move]
    exact simple_sum (nodes n) f g
  simp_rw [he]
  refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖ * ‖u‖)
    (fun n => (f.continuous.stronglyMeasurable.smul
      (hc.comp_stronglyMeasurable (nodes n).stronglyMeasurable)).aestronglyMeasurable)
    (f.integrable.norm.mul_const _) (fun n => Eventually.of_forall fun x => ?_)
    (Eventually.of_forall fun x => ?_)
  · rw [norm_smul,show ‖g (nodes n x)‖ = ‖u‖ from LinearIsometryEquiv.norm_map _ _]
  · exact tendsto_const_nhds.smul ((hc.tendsto x).comp (nodes_tend x))

theorem square_tend (f : Test) (v : Formal) :
    Tendsto (fun n => square (vacuumNumber (kinBase W)) (quadrature f v n)) atTop
      (𝓝 (‖(translations W).smear f (evaluation (kinBase W) v)‖^2)) := by
  refine ((quadrature_tend W f v).norm.pow 2).congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [GNS.square,← Realization.pairing]
  exact (inner_self_eq_norm_sq (𝕜:=ℂ) _).symm

end ChargeLimit.GNS
