import TargetGenerationWords.Primitive

/-! The quantitative estimate is needed only with primary letters in the spectators. The choice of a finite roster precedes the choice of scale or any approximation coefficients. -/

namespace TargetGenerationWords
noncomputable section
open Filter Paper TargetReconstruction
open TargetBareDifferences (diffTest moves)
open scoped ComplexConjugate Topology SchwartzMap
variable {V : Type} [AddCommGroup V] [Module ℂ V]
    {W : Word V → ℂ} {M : Submodule ℂ V} {U : Set Space}
    {F G : Context V → ℂ}
variable {d : Fin 4 → V →ₗ[ℂ] V} {A : ℕ → Set V}
variable {p s : Word V} {x : V} {f : Test} {K : Submodule ℂ (Word V → ℂ)}
open scoped Classical
def original (W : Word V → ℂ) (θ : Word V → Word V) (A : ℕ → Set V) : Prop :=
  ∀ k ≥ 10, ∀ v ∈ A k, ∀ (f : Test) (U : Set Space), HasCompactSupport f →
    IsOpen U → IsCompact (closure U) → above U → tsupport f ⊆ U →
    ∀ L : List (Word V), (∀ w ∈ L, usable A U w) →
      ∃ (C : ℝ) (r : ℕ → ℝ), Tendsto r atTop atTop ∧
        ∀ᶠ q in atTop, ∃ E : SumOf V, (∀ t ∈ E, Inside (lowerSpan A k) U t.2 ∧
          t.2.length ≤ 4) ∧
          ∀ w ∈ L, osNorm W θ (error (v,f) E w) ≤ C * r q ^ (-(4/5 : ℝ))

variable {θ : Word V → Word V} {k : ℕ} {v : V}

theorem primary_estimate (os : OS W θ) (est : original W θ A) (hk : k ≥ 10) (hv : v ∈ A k)
    (cf : HasCompactSupport f) (op : IsOpen U) (cp : IsCompact (closure U))
    (ab : above U) (sub : tsupport f ⊆ U)
    {L : List (Word V)} (bl : ∀ w ∈ L, usable A U w) {ε : ℝ} (ep : 0 < ε) :
    ∃ E : SumOf V, (∀ t ∈ E, Inside (lowerSpan A k) U t.2) ∧
      ∀ w ∈ L, ‖evaluate (v,f) E (row W U w)‖ ≤ ε := by
  obtain ⟨C,r,t,g⟩ := est k hk v hv f U cf op cp ab sub L bl
  have z : Tendsto (fun q => C * r q ^ (-(4/5 : ℝ))) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (y := (4/5 : ℝ)) (by norm_num)).comp t).const_mul C
  obtain ⟨q,⟨E,i,e⟩,u⟩ := (g.and (z.eventually_le_const ep)).exists
  have lowE : ∀ t ∈ E, Inside (lowerSpan A k) U t.2 := fun z hz => (i z hz).1
  refine ⟨E,lowE,fun w hw => ?_⟩
  obtain ⟨a,b⟩ := (bl w hw).1
  have x := single (M := ⊤) (v := v) cf sub Submodule.mem_top
  rw [observe ⟨x.1,x.2.2⟩ lowE]
  exact (one_error os (inside_future ab a b x)
    (fun t ht => inside_future ab a b (lowE _ ht))).trans ((e w hw).trans u)

theorem full_estimate (a : Words.SmearedLaws W) (m : moves W d) (b : covered W d A)
    (os : OS W θ) (est : original W θ A) (hk : k ≥ 10) (hv : v ∈ A k) :
    rightApprox W (lowerSpan A k) v := by
  apply place a
  intro f D cf op cp ab sub L bl ε ep
  obtain ⟨K,δ,hδ,i,j⟩ := spectator_list a m b (U := D) bl ep
  obtain ⟨E,hE,e⟩ := primary_estimate os est hk hv cf op cp ab sub i hδ
  refine ⟨E,hE,fun w hw => ?_⟩
  have r := j _ e w hw
  have x := single (M := ⊤) (v := v) cf sub Submodule.mem_top
  rwa [observe ⟨x.1,x.2.2⟩ hE] at r

end
end TargetGenerationWords

#print axioms TargetGenerationWords.original
#print axioms TargetGenerationWords.primary_estimate
#print axioms TargetGenerationWords.full_estimate
