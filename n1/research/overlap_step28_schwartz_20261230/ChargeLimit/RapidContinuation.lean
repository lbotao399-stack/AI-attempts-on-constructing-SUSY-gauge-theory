import ChargeLimit.BoostSmoothing

/-! Analytic continuation in one rapidity variable. Real covariance
is used on a sequence approaching zero. The path of transformed
configurations only has to stay in the tube along the segment. -/
noncomputable section
open Paper Filter Complex
open scoped Topology InnerProductSpace
namespace ChargeLimit.Wedge
open Physical Ordered
variable {T : QuantumTheory} (W : SectorBase T) {k : ℕ}
  {a : ℝ} (x : Vacua.Fixed W)

def value (a : ℝ) (x : Vacua.Fixed W) (l : Fin k → Paper.Field) (z : ComplexPoints k)
    (u : ℂ) := amplitude W (gamma W a x u) l z

lemma value_entire (l : Fin k → Paper.Field) {z : ComplexPoints k} (hz : z ∈ tube k) :
    Differentiable ℂ (value W a x l z) := by
  obtain ⟨v,hv⟩ := amplitude_vector W l hz
  unfold value
  simp only [hv]
  exact gamma_entire W a x v

def expansion (a : ℝ) (x : Vacua.Fixed W) (l : Fin k → Paper.Field)
    (z : ComplexPoints k) (u s : ℂ) :=
  ∑ m, weight s l m * value W a x m (move s z) u

lemma expansion_diff (hs : SpectrumCondition T) (l : Fin k → Paper.Field)
    (z : ComplexPoints k) (u : ℂ) :
    DifferentiableOn ℂ (expansion W a x l z u) ((fun s => move s z) ⁻¹' tube k) := by
  apply DifferentiableOn.fun_sum
  intro m _
  exact (weight_analytic l m).differentiableOn.mul
    ((amplitude_analytic W hs (gamma W a x u) m).comp
      (move_analytic z).differentiableOn (fun _ h => h))

theorem value_covariant (hs : SpectrumCondition T) (ha : a ≠ 0)
    (l : Fin k → Paper.Field) {z : ComplexPoints k} (u : ℂ) {p : ℂ}
    (hp : ∀ s ∈ segment ℝ (0:ℂ) p, move s z ∈ tube k) :
    value W a x l z (u+p) = expansion W a x l z u p := by
  let U := (fun s => move s z) ⁻¹' tube k
  have ho : IsOpen U := (tube_open k).preimage (move_analytic z).continuous
  have h₀ : (0:ℂ) ∈ U := hp _ (left_mem_segment ℝ 0 p)
  have hz : z ∈ tube k := by simpa only [move_zero] using hp _ (left_mem_segment ℝ 0 p)
  have hF : AnalyticOnNhd ℂ (fun s => value W a x l z (u+s)) (segment ℝ 0 p) := by
    have hd := (value_entire (a:=a) W x l hz).comp
      ((differentiable_const (𝕜:=ℂ) u).add (differentiable_id (𝕜:=ℂ)))
    exact fun _ _ => hd.analyticAt _
  have hG : AnalyticOnNhd ℂ (expansion W a x l z u) (segment ℝ 0 p) :=
    fun s h => (expansion_diff W x hs l z u).analyticOnNhd ho s (hp s h)
  have ht : Tendsto (fun n => (node n:ℂ)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨nodes_tend,Eventually.of_forall fun n => ?_⟩
    exact ofReal_ne_zero.mpr (node_pos n).ne'
  have h : ∃ᶠ s in 𝓝[≠] (0:ℂ), value W a x l z (u+s) = expansion W a x l z u s := by
    apply ht.frequently
    apply Eventually.frequently
    filter_upwards [nodes_tend.eventually (ho.mem_nhds h₀)] with n hn
    rw [value,gamma_shift W ha]
    exact amplitude_covariant W hs _ _ _ hz hn
  exact hF.eqOn_of_preconnected_of_frequently_eq hG (convex_segment _ _).isPreconnected
    (left_mem_segment ℝ 0 p) h (right_mem_segment ℝ 0 p)

theorem turn_value (hs : SpectrumCondition T) (ha : a ≠ 0) (b : Bool)
    (l : Fin k → Paper.Field) {z : ComplexPoints k} (u : ℂ)
    (hp : ∀ s ∈ segment ℝ (0:ℂ) (quarter b), move s z ∈ tube k) :
    value W a x l z u = factor b l *
      value W a x (reflect ∘ l) (move (quarter b) z) (u - quarter b) := by
  have h := value_covariant W x hs ha l (u - quarter b) hp
  rw [sub_add_cancel,expansion,collapse] at h
  exact h

end ChargeLimit.Wedge
