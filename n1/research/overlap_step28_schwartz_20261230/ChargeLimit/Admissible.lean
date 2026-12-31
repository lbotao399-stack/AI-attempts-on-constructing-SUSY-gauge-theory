import ChargeLimit.DomainSequence

/-! Simultaneous graph bounds for each pair of compact polynomials. -/
noncomputable section
open Paper Filter
open scoped Topology InnerProductSpace
namespace ChargeLimit.Vacua
open Physical
variable {T : QuantumTheory} {x y : T.H} {A B : Op T}

def Approx (A B : Op T) (x : T.H) : Prop :=
  ∃ (u : ℕ → T.domain) (C D : ℝ), Tendsto (fun n => (u n:T.H)) atTop (𝓝 x) ∧
    (∀ n, ‖(A (u n):T.H)‖ ≤ C) ∧ ∀ n, ‖(B (u n):T.H)‖ ≤ D

def Accessible (T : QuantumTheory) : Submodule ℂ T.H where
  carrier := {x | ∀ A B : Op T, LocalPoly A → LocalPoly B → Approx A B x}
  zero_mem' A B _ _ := ⟨fun _ => 0,0,0,tendsto_const_nhds,by simp,by simp⟩
  add_mem' hx hy A B ha hb := by
    obtain ⟨u,C,D,hu,hA,hB⟩ := hx A B ha hb
    obtain ⟨v,E,F,hv,hC,hD⟩ := hy A B ha hb
    refine ⟨fun n => u n+v n,C+E,D+F,hu.add hv,fun n => ?_,fun n => ?_⟩
    · rw [map_add,Submodule.coe_add]
      exact (norm_add_le _ _).trans (add_le_add (hA n) (hC n))
    rw [map_add,Submodule.coe_add]
    exact (norm_add_le _ _).trans (add_le_add (hB n) (hD n))
  smul_mem' z _ hx A B ha hb := by
    obtain ⟨u,C,D,hu,hA,hB⟩ := hx A B ha hb
    refine ⟨fun n => z • u n,‖z‖*C,‖z‖*D,hu.const_smul z,fun n => ?_,fun n => ?_⟩
    · rw [map_smul,Submodule.coe_smul,norm_smul]
      exact mul_le_mul_of_nonneg_left (hA n) (norm_nonneg _)
    rw [map_smul,Submodule.coe_smul,norm_smul]
    exact mul_le_mul_of_nonneg_left (hB n) (norm_nonneg _)

def controlled (A B : Op T) (C D : ℝ) : Set T.H :=
  {x | ∃ u : T.domain, (u:T.H) = x ∧ ‖(A u:T.H)‖ ≤ C ∧ ‖(B u:T.H)‖ ≤ D}

lemma controlled_convex (A B : Op T) (C D : ℝ) : Convex ℝ (controlled A B C D) := by
  rintro _ ⟨u,rfl,hA,hB⟩ _ ⟨v,rfl,hC,hD⟩ c d hc hd hcd
  refine ⟨(c:ℂ) • u+(d:ℂ) • v,by rw [Submodule.coe_add,Submodule.coe_smul,Submodule.coe_smul,
    Complex.coe_smul,Complex.coe_smul],?_⟩
  have h (F : Op T) (K : ℝ) (hu : ‖(F u:T.H)‖ ≤ K) (hv : ‖(F v:T.H)‖ ≤ K) :
      ‖(F ((c:ℂ) • u+(d:ℂ) • v):T.H)‖ ≤ K := by
    rw [map_add,map_smul,map_smul,Submodule.coe_add,Submodule.coe_smul,Submodule.coe_smul]
    apply (norm_add_le _ _).trans
    rw [norm_smul,norm_smul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg hc,
      Real.norm_of_nonneg hd]
    exact (add_le_add (mul_le_mul_of_nonneg_left hu hc) (mul_le_mul_of_nonneg_left hv hd)).trans_eq
      (by rw [← add_mul,hcd,one_mul])
  exact ⟨h A C hA hC,h B D hB hD⟩

lemma approx_closure {C D : ℝ} (h : x ∈ closure (controlled A B C D)) : Approx A B x := by
  obtain ⟨w,hw,ht⟩ := mem_closure_iff_seq_limit.mp h
  choose u hu hA hB using hw
  exact ⟨u,C,D,ht.congr' (Eventually.of_forall fun n => (hu n).symm),hA,hB⟩

end ChargeLimit.Vacua
