import D4Bridge.ColumnFunctions

/-! Complement a stable subspace inside a sum of simple subspaces. Maximality is taken in the ambient module, which need not be a sum of simples. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate Classical
variable {V : Type} [AddCommGroup V] [Module ℂ V]
    {Λ : Type} [Group Λ] {A : Λ →* Module.End ℂ V}
theorem spin_sup {U W : Submodule ℂ V} (hu : spinStable A U) (hw : spinStable A W) :
    spinStable A (U ⊔ W) := by
  intro g x hx
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
  exact Submodule.mem_sup.mpr ⟨_,hu g a ha,_,hw g b hb,(map_add _ _ _).symm⟩

theorem spin_maximal (A : Λ →* Module.End ℂ V) (U : Submodule ℂ V) :
    ∃ W : Submodule ℂ V, spinStable A W ∧ Disjoint U W ∧
      ∀ Y, spinStable A Y → Disjoint U Y → W ≤ Y → Y ≤ W := by
  let s := {W : Submodule ℂ V | spinStable A W ∧ Disjoint U W}
  have h0 : (⊥ : Submodule ℂ V) ∈ s := by
    refine ⟨?_,disjoint_bot_right⟩
    intro g x hx
    simp [(Submodule.mem_bot ℂ).mp hx]
  have hc : ∀ c ⊆ s, IsChain (· ≤ ·) c → ∀ y ∈ c,
      ∃ ub ∈ s, ∀ z ∈ c, z ≤ ub := by
    intro c hs ch y hy
    have hd := ch.directedOn
    have hn : c.Nonempty := ⟨y,hy⟩
    refine ⟨sSup c,⟨?_,?_⟩,fun z hz => le_sSup hz⟩
    · intro g x hx
      obtain ⟨W,hw,hx⟩ := (Submodule.mem_sSup_of_directed hn hd).mp hx
      exact (Submodule.mem_sSup_of_directed hn hd).mpr ⟨W,hw,(hs hw).1 g x hx⟩
    · apply Submodule.disjoint_def.mpr
      intro x ha hb
      obtain ⟨W,hw,hx⟩ := (Submodule.mem_sSup_of_directed hn hd).mp hb
      exact Submodule.disjoint_def.mp (hs hw).2 x ha hx
  obtain ⟨W,_,hw,hm⟩ := zorn_le_nonempty₀ s hc ⊥ h0
  exact ⟨W,hw.1,hw.2,fun Y hY hd hW => hm ⟨hY,hd⟩ hW⟩

theorem spin_disjoint_add {U W Y : Submodule ℂ V} (hw : Disjoint U W)
    (hy : Disjoint Y (U ⊔ W)) : Disjoint U (W ⊔ Y) := by
  apply Submodule.disjoint_def.mpr
  intro x hu hx
  obtain ⟨a,ha,b,hb,e⟩ := Submodule.mem_sup.mp hx
  have hb' : b ∈ U ⊔ W := Submodule.mem_sup.mpr ⟨x,hu,-a,W.neg_mem ha,by rw [← e]; abel⟩
  have h0 := Submodule.disjoint_def.mp hy b hb hb'
  rw [h0,add_zero] at e
  exact Submodule.disjoint_def.mp hw x hu (e ▸ ha)

theorem spin_retract {X : Type} [AddCommGroup X] [Module ℂ X] {j : X →ₗ[ℂ] V}
    (hj : Function.Injective j) {W : Submodule ℂ V} (hw : Disjoint (LinearMap.range j) W) :
    ∃ p : V →ₗ[ℂ] X, (∀ x, p (j x) = x) ∧ ∀ v ∈ W, p v = 0 := by
  have hi : Function.Injective (W.mkQ.comp j) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    have h : j x ∈ W := (Submodule.Quotient.mk_eq_zero W).mp hx
    exact hj ((Submodule.disjoint_def.mp hw _ (LinearMap.mem_range_self _ x) h).trans
      (map_zero j).symm)
  obtain ⟨l,hl⟩ := (W.mkQ.comp j).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  refine ⟨l.comp W.mkQ,fun x => LinearMap.congr_fun hl x,fun v hv => ?_⟩
  rw [LinearMap.comp_apply,Submodule.mkQ_apply,(Submodule.Quotient.mk_eq_zero W).mpr hv,map_zero]

#print axioms XuGap.NativeSchwartz.spin_sup
#print axioms XuGap.NativeSchwartz.spin_maximal
#print axioms XuGap.NativeSchwartz.spin_disjoint_add
#print axioms XuGap.NativeSchwartz.spin_retract
end XuGap.NativeSchwartz
