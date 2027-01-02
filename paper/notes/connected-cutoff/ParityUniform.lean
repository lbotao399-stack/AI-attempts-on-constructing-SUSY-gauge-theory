import FieldUniform
import FieldParity

/-! # Uniform reflection estimate with both fermion parities

The trace hypotheses are shared by both blocks. We require the same
response estimate for each of the two diagonal tests separately.
-/
namespace Paper.Reflection
open Occupied Filter MeasureTheory
open scoped ComplexOrder Topology
noncomputable section
universe u

theorem gradedFieldProducts_sign_uniform (n : ℕ → ℕ+)
    (hn : Tendsto (fun j => (n j).val) atTop atTop)
    (k q : ℕ) {A R C ε : ℝ} (hA : 0 ≤ A) (hR : 1 ≤ R) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ j in atTop,
      let N := n j
      Even N.val →
      ∀ (β : ℝ) {w : SU2 → ℝ} (hw : IsCutoff w)
        (a e d : ℕ) (m : ℝ), 0 < m → m ≤ 1 → m⁻¹ ≤ (N.val:ℝ)^d →
      ((2*(e+(a+d)*k)+d+9:ℕ):ℝ) ≤ Real.log (N.val:ℝ) →
      let V := massPartition (opposite N) (stripPath (weightLaw (wilsonFamily N β hw)) 1)
      2*m*_root_.deriv V m ≤ V m →
      ∀ (Z : Matrix Field Field ℂ) {ι : Type u} (s : Finset ι)
        (l : ι → List (Lattice N × Field)) (c : ι → C(GaugeField (N*2), ℂ)),
      (∀ z i : Field, ¬ (z.fermionic ↔ i.fermionic) → Z z i = 0) →
      (∀ i ∈ s, ∀ p ∈ l i, (p.1 3).val < N.val/2) →
      (∀ i ∈ s, ∀ U V : GaugeField (N*2),
        (∀ e ∈ boundaryEdges N ∪ positiveEdges N, U e = V e) → c i U = c i V) →
      (∀ i ∈ s, (l i).length ≤ k) →
      (∀ U, ∑ i ∈ s, ‖c i U‖ ≤ A * (N.val:ℝ)^e) →
      (∀ z, ∑ i, ‖Z z i‖ ≤ R * (N.val:ℝ)^a) →
      (∀ b : Bool, ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ x ∈ stripSites N,
        ‖stripResponse β hw (fieldProductsPair (opposite N) Z (parityBlock s l b) l c b) x t‖ ≤
          C * Real.log (N.val:ℝ)^q / (N.val:ℝ)^4) →
      ∃ z : ℂ, 0 ≤ z ∧ ‖z - expectation β w (gradedFieldProductsPair (opposite N) Z s l c)‖ < ε := by
  filter_upwards [fieldProducts_sign_uniform.{u} n hn k q hA hR hC (half_pos hε)] with j hj
  intro N hN β w hw a e d m hm hm1 hd hp V hV Z ι s l c hZ hs hl hk hc hrow hr
  have hb (b : Bool) : ∃ z : ℂ, 0 ≤ z ∧
      ‖z - expectation β w (fieldProductsPair (opposite N) Z (parityBlock s l b) l c b)‖ < ε/2 := by
    have sub : parityBlock s l b ⊆ s := fun _ hi => ((parityBlock_mem s l).mp hi).1
    exact hj hN β hw a e d m hm hm1 hd hp hV Z (parityBlock s l b) l c b hZ
      (fun i hi => hs i (sub hi)) (fun _ hi => ((parityBlock_mem s l).mp hi).2)
      (fun i hi => hl i (sub hi)) (fun i hi => hk i (sub hi))
      (fun U => (Finset.sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => norm_nonneg (c i U))).trans
        (hc U)) hrow (hr b)
  obtain ⟨z₀,h₀,e₀⟩ := hb false
  obtain ⟨z₁,h₁,e₁⟩ := hb true
  refine ⟨z₀+z₁,add_nonneg h₀ h₁,?_⟩
  rw [gradedFieldProductsPair_expectation (opposite N) Z hZ β w s l c hw,add_sub_add_comm]
  exact (norm_add_le _ _).trans_lt ((add_lt_add e₀ e₁).trans_eq (add_halves ε))

variable {N : ℕ+} {k : ℕ} (a : ℝ) (f : (Fin k → Space) → ℂ)

/-- The gauge-independent coefficient in Paper.latticeCorrelation. -/
def latticeCoefficient (x : Fin k → Lattice N) : C(GaugeField (N*2), ℂ) :=
  ContinuousMap.const _ ((a:ℂ)^(4*k) * f (fun j => position a (x j)))

theorem latticeCoefficient_bound (ha : 0 ≤ a) {D B : ℝ} (hD : (N.val:ℝ) * a = D)
    (hf : ∀ x : Fin k → Lattice N, ‖f (fun j => position a (x j))‖ ≤ B)
    (s : Finset (Fin k → Lattice N)) (U : GaugeField (N*2)) :
    ∑ x ∈ s, ‖latticeCoefficient a f x U‖ ≤ D^(4*k) * B := by
  calc
    _ ≤ ∑ x : Fin k → Lattice N, ‖latticeCoefficient a f x U‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) (fun _ _ _ => norm_nonneg _)
    _ ≤ ∑ _x : Fin k → Lattice N, a^(4*k) * B := by
      refine Finset.sum_le_sum fun x _ => ?_
      change ‖(a:ℂ)^(4*k) * f (fun j => position a (x j))‖ ≤ _
      rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg ha]
      exact mul_le_mul_of_nonneg_left (hf x) (pow_nonneg ha _)
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Lattice,Fintype.card_fun,
        Fintype.card_fin,ZMod.card]
      push_cast
      rw [← hD,mul_pow,pow_mul (N.val:ℝ),mul_assoc]

/-- The bound also holds for any restriction to positive times or ordered tuples. -/
theorem latticeCoefficient_sup (ha : 0 ≤ a) {D : ℝ} (hD : (N.val:ℝ) * a = D)
    (s : Finset (Fin k → Lattice N)) (U : GaugeField (N*2)) :
    ∑ x ∈ s, ‖latticeCoefficient a f x U‖ ≤ D^(4*k) *
      Finset.univ.sup' Finset.univ_nonempty
        (fun x : Fin k → Lattice N => ‖f (fun j => position a (x j))‖) :=
  latticeCoefficient_bound a f ha hD (fun x => Finset.le_sup'
    (fun y : Fin k → Lattice N => ‖f (fun j => position a (y j))‖) (Finset.mem_univ x)) s U

variable (β : ℝ) {w : SU2 → ℝ} (hw : IsCutoff w) (Z : Matrix Field Field ℂ)

include hw in
theorem fieldSum_const_expectation {ι : Type*} (s : Finset ι)
    (l : ι → List (Lattice N × Field)) (c : ι → ℂ) :
    expectation β w (fieldSum Z s l (fun i => ContinuousMap.const _ (c i))) =
      ∑ i ∈ s, c i * expectation β w (fieldProduct Z (l i)) := by
  let F := fieldSum Z s l (fun i => ContinuousMap.const _ (c i))
  have hF (i : ι) : Integrable (ConnectedCutoff.reading β w (fieldProduct Z (l i)))
      (gaugeMeasure (N*2)) := ConnectedCutoff.finite hw (fieldProduct_tame Z (l i))
  have e : ConnectedCutoff.reading β w F = fun U =>
      ∑ i ∈ s, c i * ConnectedCutoff.reading β w (fieldProduct Z (l i)) U := by
    funext U
    simp only [ConnectedCutoff.reading,F,fieldSum,ContinuousMap.const_apply,Finset.mul_sum,
      mul_smul_comm,map_sum,map_smul,smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
  have hI : latticeIntegral β w F = ∑ i ∈ s, c i * latticeIntegral β w (fieldProduct Z (l i)) := by
    change (∫ U, ConnectedCutoff.reading β w F U ∂gaugeMeasure (N*2)) = _
    rw [e,integral_finsetSum _ (fun i _ => (hF i).const_mul (c i))]
    exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
  change expectation β w F = _
  simp only [expectation,hI,Finset.sum_div,mul_div_assoc]

include hw in
/-- Identify the single-test field sum with the exact target normalization. -/
theorem latticeCorrelation_fieldSum (l : Fin k → Field) :
    latticeCorrelation (N:=N) a β w Z l f =
      expectation β w (fieldSum Z Finset.univ
        (fun x : Fin k → Lattice N => List.ofFn fun i => (x i,l i))
        (latticeCoefficient a f)) := by
  rw [latticeCorrelation]
  refine Eq.trans ?_ (fieldSum_const_expectation β hw Z Finset.univ
    (fun x : Fin k → Lattice N => List.ofFn fun i => (x i,l i))
    (fun x => (a:ℂ)^(4*k) * f (fun j => position a (x j)))).symm
  refine Finset.sum_congr rfl fun x _ => ?_
  have he := funext (fieldProduct_ofFn Z x l)
  rw [he]

include hw in
theorem latticeCorrelation_fieldSum_restrict (l : Fin k → Field)
    (s : Finset (Fin k → Lattice N))
    (hs : ∀ x ∉ s, f (fun j => position a (x j)) = 0) :
    latticeCorrelation (N:=N) a β w Z l f =
      expectation β w (fieldSum Z s
        (fun x : Fin k → Lattice N => List.ofFn fun i => (x i,l i))
        (latticeCoefficient a f)) := by
  rw [latticeCorrelation_fieldSum a f β hw Z l]
  apply congrArg (expectation β w)
  funext U
  refine (Finset.sum_subset (Finset.subset_univ s) ?_).symm
  intro x _ hx
  simp only [latticeCoefficient,ContinuousMap.const_apply,hs x hx,mul_zero,zero_smul]

end
end Paper.Reflection
