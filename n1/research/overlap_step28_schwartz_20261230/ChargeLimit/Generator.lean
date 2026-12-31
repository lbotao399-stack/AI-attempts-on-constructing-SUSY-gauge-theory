import ChargeLimit.ClosedPair
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! The closure of −i times the orbit derivative. In addition to
essential self-adjointness, identify the entire closed graph by strong
differentiability in the original Hilbert space. -/
noncomputable section
open Filter Complex
open scoped Topology InnerProductSpace
namespace ChargeLimit.Flow
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {D : Submodule ℂ H} (F : Flow D)

def generator : D →ₗ[ℂ] H := (-I : ℂ) • F.velocity

lemma generator_commutes : F.Commutes F.generator := by
  intro t u
  simp only [generator,LinearMap.smul_apply,F.velocity_act,map_smul]

lemma generator_symmetric (b u : D) :
    ⟪F.generator b,(u:H)⟫_ℂ = ⟪(b:H),F.generator u⟫_ℂ := by
  have hb : HasDerivAt (fun t => F.U t b) (F.velocity b) 0 := (F.diff b).hasDerivAt
  have hu : HasDerivAt (fun t => F.U t u) (F.velocity u) 0 := (F.diff u).hasDerivAt
  have he := hb.inner ℂ hu
  have ht : (fun t => ⟪F.U t b,F.U t u⟫_ℂ) = fun _ => ⟪(b:H),(u:H)⟫_ℂ := by
    funext t
    exact (F.U t).inner_map_map _ _
  rw [ht,F.zero,F.zero] at he
  have hz := he.unique (hasDerivAt_const (0:ℝ) ⟪(b:H),(u:H)⟫_ℂ)
  rw [generator,LinearMap.smul_apply,LinearMap.smul_apply,inner_smul_left,inner_smul_right,
    map_neg,Complex.conj_I,neg_neg,← add_eq_zero_iff_neg_eq.mp hz]
  ring

variable [CompleteSpace H]

lemma generator_avg (t : ℝ) (u : D) :
    F.avg t (F.generator u) = -I • (F.U t u - (u:H)) := by
  change F.avgL t (-I • F.velocity u) = _
  rw [map_smul]
  exact congrArg (fun x : H => -I • x) (F.avg_velocity t u)

lemma generator_regular (hd : Dense (D : Set H)) (t : ℝ) (x : H) :
    (F.avg t x,-I • (F.U t x - x)) ∈ (operator F.generator).graph.topologicalClosure := by
  have hs := (operator F.generator).graph.isClosed_topologicalClosure.preimage
    ((F.avgL t).continuous.prodMk ((F.U t).continuous.sub continuous_id |>.const_smul (-I)))
  refine closure_minimal ?_ hs (hd x)
  intro v hv
  have he := smoothed_graph F.generator_commutes t ⟨v,hv⟩
  rw [F.generator_avg] at he
  exact he

theorem generator_maximal (hd : Dense (D : Set H)) :
    (operator F.generator).closure = (operator F.generator).adjoint :=
  maximal_of_regularization hd F.generator_symmetric F.generator_commutes
    (fun t x => ⟨_,F.generator_regular hd t x⟩)

theorem generator_selfadjoint (hd : Dense (D : Set H)) :
    IsSelfAdjoint (operator F.generator).closure := by
  have hc := (closable hd F.generator_symmetric).2.2.1
  exact (adjoint_closure _ hd hc).trans (F.generator_maximal hd).symm

lemma generator_identity {x y : H}
    (hy : (x,y) ∈ (operator F.generator).graph.topologicalClosure) (t : ℝ) :
    F.U t x - x = I • F.avg t y := by
  have hs : IsClosed {p : H × H | F.U t p.1 - p.1 = I • F.avgL t p.2} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  refine closure_minimal ?_ hs hy
  intro p hp
  obtain ⟨u,rfl⟩ := ((operator F.generator).mem_graph_iff').mp hp
  change F.U t u - (u:H) = I • F.avg t (F.generator u)
  rw [F.generator_avg,smul_smul,mul_neg,I_mul_I,neg_neg,one_smul]

theorem generator_graph (hd : Dense (D : Set H)) (x y : H) :
    (x,y) ∈ (operator F.generator).closure.graph ↔ HasDerivAt (fun t => F.U t x) (I • y) 0 := by
  have hc := (closable hd F.generator_symmetric).2.2.1
  rw [← hc.graph_closure_eq_closure_graph,hasDerivAt_iff_tendsto_slope_zero]
  simp only [zero_add,F.zero]
  constructor
  · intro hy
    apply ((F.avg_limit y).const_smul I).congr'
    filter_upwards with t
    rw [F.generator_identity hy,smul_comm I]
  · intro ht
    have he := ht.const_smul (-I)
    rw [smul_smul,neg_mul,I_mul_I,neg_neg,one_smul] at he
    apply (operator F.generator).graph.isClosed_topologicalClosure.mem_of_tendsto
      ((F.avg_limit x).prodMk_nhds he)
    filter_upwards with t
    rw [smul_comm (-I)]
    exact ((operator F.generator).graph.topologicalClosure.restrictScalars ℝ).smul_mem
      t⁻¹ (F.generator_regular hd t x)

theorem generator_domain (hd : Dense (D : Set H)) (x : H) :
    x ∈ (operator F.generator).closure.domain ↔
      DifferentiableAt ℝ (fun t => F.U t x) 0 := by
  constructor
  · intro hx
    exact ((F.generator_graph hd _ _).mp
      ((operator F.generator).closure.mem_graph ⟨x,hx⟩)).differentiableAt
  intro hx
  have h := hx.hasDerivAt
  let y := -I • deriv (fun t => F.U t x) 0
  have hy : HasDerivAt (fun t => F.U t x) (I • y) 0 := by
    rwa [show I • y = deriv (fun t => F.U t x) 0 by
      unfold y; rw [smul_smul,mul_neg,I_mul_I,neg_neg,one_smul]]
  obtain ⟨u,hu⟩ := (operator F.generator).closure.mem_graph_iff'.mp
    ((F.generator_graph hd x y).mpr hy)
  exact (show (u:H) = x from congrArg Prod.fst hu) ▸ u.property

end ChargeLimit.Flow
