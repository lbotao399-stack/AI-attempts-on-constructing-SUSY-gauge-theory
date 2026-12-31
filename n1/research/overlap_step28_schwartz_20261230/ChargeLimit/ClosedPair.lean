import ChargeLimit.Partial
import ChargeLimit.Smoothing

/-! A time-translation invariant adjoint pair on a dense domain. The
energy inequality for just the first operator suffices for one equality
between a graph closure and a maximal adjoint. -/
noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace ChargeLimit.Flow
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {D : Submodule ℂ H} {F : Flow D} {Q R : D →ₗ[ℂ] H} {C : ℝ}

lemma move_back (F : Flow D) (t : ℝ) (b x : H) : ⟪b,F.U t x⟫_ℂ = ⟪F.U (-t) b,x⟫_ℂ := by
  rw [← (F.U (-t)).inner_map_map,← F.add,neg_add_cancel,F.zero]

variable [CompleteSpace H]

lemma smoothed_graph (hQ : F.Commutes Q) (t : ℝ) (u : D) :
    (F.avg t u,F.avg t (Q u)) ∈ (operator Q).graph.topologicalClosure := by
  have hg (s : ℝ) : (F.U s u,F.U s (Q u)) ∈ (operator Q).graph := by
    rw [← hQ]
    exact (operator Q).mem_graph (F.act s u)
  have ht := subspace_integral (operator Q).graph _
    ((F.cont (u:H)).prodMk (F.cont (Q u))) hg t
  rw [integral_pair (F.cont (u:H)) (F.cont (Q u))] at ht
  exact ht

lemma extended_graph (hd : Dense (D : Set H)) (hQ : F.Commutes Q) (hc : F.EnergyControl Q C)
    (t : ℝ) (x : H) :
    (F.avg t x,extended hQ hc t x) ∈ (operator Q).graph.topologicalClosure := by
  have h := (operator Q).graph.isClosed_topologicalClosure.preimage
    ((F.avgL t).continuous.prodMk (extended hQ hc t).continuous)
  refine closure_minimal ?_ h (hd x)
  intro b hb
  change (F.avg t b,extended hQ hc t b) ∈ (operator Q).graph.topologicalClosure
  simpa only [extended_on hd hQ hc t ⟨b,hb⟩] using smoothed_graph hQ t ⟨b,hb⟩

lemma integrate_inner (F : Flow D) (t : ℝ) (b x : H) :
    ⟪b,F.avg t x⟫_ℂ = ∫ s in (0:ℝ)..t, ⟪b,F.U s x⟫_ℂ :=
  ((innerSL ℂ b).intervalIntegral_comp_comm (μ:=volume)
    ((F.cont x).intervalIntegrable 0 t)).symm

lemma smoothed_dual (hR : F.Commutes R) {x y : H}
    (hy : ∀ u : D, ⟪R u,x⟫_ℂ = ⟪(u:H),y⟫_ℂ) (t : ℝ) (u : D) :
    ⟪R u,F.avg t x⟫_ℂ = ⟪(u:H),F.avg t y⟫_ℂ := by
  rw [integrate_inner,integrate_inner]
  apply intervalIntegral.integral_congr
  intro s _
  change ⟪R u,F.U s x⟫_ℂ = ⟪(u:H),F.U s y⟫_ℂ
  rw [move_back,move_back F s (u:H),← hR]
  exact hy _

omit [CompleteSpace H] in
lemma formal_on_closure (ha : ∀ b u : D, ⟪R b,(u:H)⟫_ℂ = ⟪(b:H),Q u⟫_ℂ)
    {x y : H} (hh : (x,y) ∈ (operator Q).graph.topologicalClosure) (b : D) :
    ⟪R b,x⟫_ℂ = ⟪(b:H),y⟫_ℂ := by
  have hs : IsClosed {p : H × H | ⟪R b,p.1⟫_ℂ = ⟪(b:H),p.2⟫_ℂ} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  refine closure_minimal ?_ hs hh
  intro p hp
  obtain ⟨v,rfl⟩ := ((operator Q).mem_graph_iff').mp hp
  exact ha b v

/-- For members of the maximal adjoint domain of R, the second
coordinate of the regularized graph is forced by the inner products
on D. We only need that such a second coordinate exists. -/
theorem graph_of_form (hd : Dense (D : Set H))
    (ha : ∀ b u : D, ⟪R b,(u:H)⟫_ℂ = ⟪(b:H),Q u⟫_ℂ)
    (hR : F.Commutes R)
    (reg : ∀ t x, ∃ y, (F.avg t x,y) ∈ (operator Q).graph.topologicalClosure)
    {x y : H} (hy : ∀ u : D, ⟪R u,x⟫_ℂ = ⟪(u:H),y⟫_ℂ) :
    (x,y) ∈ (operator Q).graph.topologicalClosure := by
  have hg (t : ℝ) : (F.avg t x,F.avg t y) ∈ (operator Q).graph.topologicalClosure := by
    obtain ⟨z,hh⟩ := reg t x
    have he : z = F.avg t y :=
      hd.eq_of_inner_right ℂ fun b hb =>
        (formal_on_closure ha hh ⟨b,hb⟩).symm.trans (smoothed_dual hR hy t ⟨b,hb⟩)
    rwa [← he]
  apply (operator Q).graph.isClosed_topologicalClosure.mem_of_tendsto
    ((F.avg_limit x).prodMk_nhds (F.avg_limit y))
  refine Eventually.of_forall fun t => ?_
  exact ((operator Q).graph.topologicalClosure.restrictScalars ℝ).smul_mem t⁻¹ (hg t)

theorem maximal_of_regularization (hd : Dense (D : Set H))
    (ha : ∀ b u : D, ⟪R b,(u:H)⟫_ℂ = ⟪(b:H),Q u⟫_ℂ)
    (hR : F.Commutes R)
    (reg : ∀ t x, ∃ y, (F.avg t x,y) ∈ (operator Q).graph.topologicalClosure) :
    (operator Q).closure = (operator R).adjoint := by
  obtain ⟨h₁,_,h₂,_⟩ := closable hd ha
  apply LinearPMap.eq_of_eq_graph
  rw [← h₂.graph_closure_eq_closure_graph]
  apply le_antisymm
  · exact Submodule.topologicalClosure_minimal _ (LinearPMap.le_graph_of_le h₁)
      (LinearPMap.adjoint_isClosed (T:=operator R) hd)
  rw [LinearPMap.adjoint_graph_eq_graph_adjoint (T:=operator R) hd]
  rintro ⟨x,y⟩ h
  rw [Submodule.mem_adjoint_iff] at h
  exact graph_of_form hd ha hR reg (fun u => sub_eq_zero.mp (h _ _ ((operator R).mem_graph u)))

theorem maximal (hd : Dense (D : Set H))
    (ha : ∀ b u : D, ⟪R b,(u:H)⟫_ℂ = ⟪(b:H),Q u⟫_ℂ)
    (hQ : F.Commutes Q) (hR : F.Commutes R) (hc : F.EnergyControl Q C) :
    (operator Q).closure = (operator R).adjoint :=
  maximal_of_regularization hd ha hR fun t x => ⟨_,extended_graph hd hQ hc t x⟩

end ChargeLimit.Flow

namespace ChargeLimit
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Taking the closure of a densely defined closable operator does
not change its maximal adjoint. -/
theorem adjoint_closure (T : H →ₗ.[ℂ] H) (hd : Dense (T.domain : Set H)) (hc : T.IsClosable) :
    T.closure.adjoint = T.adjoint := by
  have hd' : Dense (T.closure.domain : Set H) := hd.mono T.le_closure.1
  apply LinearPMap.eq_of_eq_graph
  rw [LinearPMap.adjoint_graph_eq_graph_adjoint hd',LinearPMap.adjoint_graph_eq_graph_adjoint hd,
    ← hc.graph_closure_eq_closure_graph]
  ext p
  rw [Submodule.mem_adjoint_iff,Submodule.mem_adjoint_iff]
  constructor
  · exact fun h a b hab => h a b (T.graph.le_topologicalClosure hab)
  intro h a b hab
  have hs : IsClosed {v : H × H | ⟪v.2,p.1⟫_ℂ - ⟪v.1,p.2⟫_ℂ = 0} :=
    isClosed_eq (by fun_prop) continuous_const
  exact closure_minimal (fun v hv => h _ _ hv) hs hab

theorem Flow.selfadjoint {D : Submodule ℂ H} {F : Flow D} {Q : D →ₗ[ℂ] H} {C : ℝ}
    (hd : Dense (D : Set H)) (ha : ∀ b u : D, ⟪Q b,(u:H)⟫_ℂ = ⟪(b:H),Q u⟫_ℂ)
    (hQ : F.Commutes Q) (hc : F.EnergyControl Q C) :
    IsSelfAdjoint (operator Q).closure := by
  have h := (closable hd ha).2.2.1
  exact (adjoint_closure _ hd h).trans (Flow.maximal hd ha hQ hQ hc).symm

end ChargeLimit
