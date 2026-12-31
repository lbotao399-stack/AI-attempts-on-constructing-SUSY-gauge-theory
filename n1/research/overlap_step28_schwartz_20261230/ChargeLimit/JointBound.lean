import ChargeLimit.MovingForms
import SchwartzKernel.Multi

/-! On a finite product of Schwartz spaces, separate continuous
linearity gives a single product seminorm estimate. The diagonal
argument includes the empty product. -/
noncomputable section
open Paper Filter SchwartzKernel
open scoped Topology
namespace ChargeLimit.Ordered

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {k : ℕ} {F : (Fin k → Test) → H}

def Separate (F : (Fin k → Test) → H) : Prop :=
  ∀ v i, VectorForm fun f => F (Function.update v i f)

namespace Separate
variable (h : Separate F)
include h

def multi (h : Separate F) : MultilinearMap ℂ (fun _ : Fin k => Test) H where
  toFun := F
  map_update_add' := by
    let I : DecidableEq (Fin k) := inferInstance
    intro inst v i f g
    obtain ⟨L,he⟩ := h v i
    have hi : inst = I := Subsingleton.elim _ _
    subst inst
    simpa only [he] using map_add L f g
  map_update_smul' := by
    let I : DecidableEq (Fin k) := inferInstance
    intro inst v i c f
    obtain ⟨L,he⟩ := h v i
    have hi : inst = I := Subsingleton.elim _ _
    subst inst
    simpa only [he] using map_smul L c f

lemma limit (u : ℕ → Fin k → Test) (v : Fin k → Test)
    (hu : ∀ i, Tendsto (fun n => u n i) atTop (𝓝 (v i))) :
    Tendsto (fun n => F (u n)) atTop (𝓝 (F v)) := by
  suffices ∀ s : Finset (Fin k), (∀ n i, i ∉ s → u n i = v i) →
      Tendsto (fun n => F (u n)) atTop (𝓝 (F v)) from this Finset.univ (by simp)
  intro s
  induction s using Finset.induction_on generalizing u v with
  | empty =>
    intro he
    have hh : u = fun _ => v := funext fun n => funext fun i => he n i (by simp)
    rw [hh]
    exact tendsto_const_nhds
  | @insert j s _ ih =>
    intro he
    let A := fun n f => F (Function.update (u n) j f)
    let G := fun f => F (Function.update v j f)
    have ha (n) : VectorForm (A n) := h (u n) j
    have hf (f) : Tendsto (fun n => A n f) atTop (𝓝 (G f)) := by
      apply ih (fun n => Function.update (u n) j f) (Function.update v j f)
      · intro i
        by_cases e : i = j
        · subst i; simp
        · simpa only [Function.update_of_ne e] using hu i
      · intro n i hi
        by_cases e : i = j
        · subst i; simp
        · simpa only [Function.update_of_ne e] using he n i (by simp [hi,e])
    simpa only [A,G,Function.update_eq_self] using VectorForm.seq ha hf (hu j)

lemma ball : ∃ m : ℕ, ∀ u : Fin k → Test, (∀ j, sn m (u j) ≤ node m) →
    ‖F u‖ ≤ ‖F 0‖ + 1 := by
  by_contra! hn
  choose u hu he using hn
  have hc (j) : Tendsto (fun n => u n j) atTop (𝓝 (0:Test)) := by
    refine ((schwartz_withSeminorms ℂ X ℂ).tendsto_nhds _ _).mpr fun ⟨a,b⟩ ε hε => ?_
    filter_upwards [eventually_ge_atTop a,eventually_ge_atTop b,
      (tendsto_nhdsWithin_iff.mp node_tendsto).1.eventually (gt_mem_nhds hε)] with n ha hb ht
    rw [sub_zero]
    exact lt_of_le_of_lt ((Finset.le_sup (f:=schwartzSeminormFamily ℂ X ℂ)
      (Finset.mem_Iic.mpr (Prod.mk_le_mk.mpr ⟨ha,hb⟩)) (u n j)).trans (hu n j)) ht
  exact ((h.limit u 0 hc).norm.eventually (gt_mem_nhds (lt_add_one _))).exists.elim
    fun n ht => (he n).not_ge (le_of_lt ht)

theorem estimate : ∃ (C : ℝ) (m : ℕ), 0 ≤ C ∧
    ∀ u : Fin k → Test, ‖F u‖ ≤ C * ∏ j, sn m (u j) := by
  obtain ⟨m,hm⟩ := h.ball
  let C := (‖F 0‖ + 1) / (node m)^k
  have hp := node_pos m
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C,m,hC,fun u => ?_⟩
  by_cases hz : ∃ i, u i = 0
  · obtain ⟨i,hi⟩ := hz
    rw [show F u = 0 from h.multi.map_coord_zero i hi,norm_zero]
    exact mul_nonneg hC (Finset.prod_nonneg fun _ _ => sn_nonneg _ _)
  push Not at hz
  have hq (i) : 0 < sn m (u i) := by
    refine lt_of_le_of_ne (sn_nonneg _ _) ?_
    intro he
    apply hz i
    ext x
    exact norm_le_zero_iff.mp ((norm_le_sn m _ x).trans he.ge)
  let t (i) : ℂ := (↑(node m / sn m (u i)) : ℂ)
  have ht (i) : ‖t i‖ = node m / sn m (u i) := by
    rw [show t i = _ from rfl,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (div_pos hp (hq i))]
  have hb := hm (fun i => t i • u i) (fun i => by
    rw [map_smul_eq_mul,ht,div_mul_cancel₀ _ (hq i).ne'])
  change ‖h.multi (fun i => t i • u i)‖ ≤ _ at hb
  rw [MultilinearMap.map_smul_univ,norm_smul,norm_prod] at hb
  simp only [ht,Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hb
  have hprod := Finset.prod_pos (s:=Finset.univ) fun i _ => hq i
  unfold C
  rw [div_mul_eq_mul_div,le_div_iff₀ (pow_pos hp k),mul_comm]
  rw [div_mul_eq_mul_div,div_le_iff₀ hprod] at hb
  exact hb

end Separate
end ChargeLimit.Ordered
