import WindowJets.Test

/-! Eliminate the auxiliary positive extension in the moving series theorem. Its output contains the selected Sprint19 covariance and mean at the original arguments. -/
namespace XuGap.WindowJets
noncomputable section
open scoped BigOperators

open Sprint19 ActualSelectedGramWindowBinding851 ActualPhysicalWindowResidual851
open Matrix Filter Topology WickJets HeldChart ActualFiniteSU2OverlapU01
open scoped Matrix.Norms.Operator
variable {G I F X E : Type} [Fintype G] [Fintype I] [Fintype F] [Fintype X]
    [DecidableEq G] [DecidableEq I] [DecidableEq X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {K : ℕ} {u : E}
    {V : E → Rows G F} {W : Windows I G} {order : X × Fin 3 ≃ I}
    {links : E → X → SU2} {t y g R Kc : ℝ} {β : ℂ}

variable [HasContDiffBump E] (n : Native K u W V links t y g R Kc β)
    (order : X × Fin 3 ≃ I) (s : Finset X) (hb : 0 < β.re)

open KernelJets Guarded
variable {γ : Type} [Fintype γ] {chart : Set (I → ℝ)}
    (sel : Selection γ I K u) (old : Finset X) {ac : ℝ}


variable {Y : Type} {P : Y → Type} (L : ∀ i, Finset (P i)) (c : Y → ℂ)
    (f : ∀ i, P i → chart → E → (I → ℝ) → ℂ) (v : Fin 1 → E)

include n hb in
theorem Native.apply
    (bd : domain order s u (offsets W V order) g chart)
    (test : Test order sel old Kc ac R chart)
    (use : ∀ (a : E → X → Fin 3 → ℝ) (A : E → Matrix I I ℝ) (D B : ℝ),
      domain order s u a g chart → Copies K s u links a g R →
      (∀ w, (A w).PosDef) → 0 ≤ D → 0 ≤ B →
      (∀ᶠ w in 𝓝 u, (∀ i j, priced K w D B (fun x => A x i j)) ∧
        (∀ i j, ‖(A w)⁻¹ i j‖ ≤ B)) →
      Support sel A β Kc ac R order.toEmbedding old chart →
      Reading order s u links β g L c a A f v) :
    Reading order s u links β g L c (offsets W V order) (fun w => y • W.cov (V w)) f v := by
  obtain ⟨V',e,hd,v₀,h,d,r,b,m⟩ := n.realize order s hb
  have q : Copies K s u links (offsets W V' order) g R :=
    ⟨n.continuous,t,n.B,n.meanRate,n.small.le,n.rows.lt,n.nn,hd,n.scale,n.move,v₀⟩
  have ha : offsets W V' order =ᶠ[𝓝 u] offsets W V order := by
    filter_upwards [e] with w hw
    funext i j
    simp only [offsets,hw]
  have hA : (fun w => y • W.cov (V' w)) =ᶠ[𝓝 u] (fun w => y • W.cov (V w)) :=
    e.fun_comp (fun x => y • W.cov x)
  have bd' : domain order s u (offsets W V' order) g chart := by
    unfold HeldChart.domain
    rw [ha.eq_of_nhds]
    exact bd
  exact transfer order s u links β g ha hA L c f v
    (use _ _ n.entryRate n.allowance bd' q h r b m (test.support order sel old d))

end
end XuGap.WindowJets
#print axioms XuGap.WindowJets.Native.apply
