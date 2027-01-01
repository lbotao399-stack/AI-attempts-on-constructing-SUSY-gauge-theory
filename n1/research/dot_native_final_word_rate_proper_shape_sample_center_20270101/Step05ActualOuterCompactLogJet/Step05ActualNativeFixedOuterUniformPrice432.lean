import Step05ActualNativeLocalBothCompositionPrice432

/-! A fixed actual smooth finite compact/implicit chart can be composed
with arbitrary period's inner native field without charging ambient
dimension. The constants are chosen once from the fixed derivatives. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped ContDiff Topology

theorem rawTopNativeFixedOuterUniformPrice432
    {F G:Type}[NormedAddCommGroup F][NormedSpace ℝ F]
      [NormedAddCommGroup G][NormedSpace ℝ G]
    (g:F→G)(z:F)(hg:ContDiffAt ℝ ⊤ g z):
    ∃C:ℝ,1≤C∧∀(E:Type)[NormedAddCommGroup E][NormedSpace ℝ E],
      ∀(f:E→F)(x:E),f x=z→ContDiffAt ℝ ⊤ f x→∀D:ℝ,1 ≤ D → 
      (∀ i : ℕ, 1 ≤ i → i ≤ 4 → ‖iteratedFDeriv ℝ i f x‖≤D^i)→
      ∀ k : ℕ, 1 ≤ k → k ≤ 4 → ‖iteratedFDeriv ℝ k (g∘f) x‖≤(C*D)^k:=by
  let A:=∑j:Fin 5,‖iteratedFDeriv ℝ j.val g z‖
  have hA:0≤A:=Finset.sum_nonneg (fun _ _=>norm_nonneg _)
  let C:=24*(1+A)
  have hC:1≤C:=by dsimp [C];linarith
  refine ⟨C,hC,?_⟩
  intro E _ _ f x hx hf D hD hJet k hk1 hk4
  have h1:ContDiffAt ℝ k f x:=hf.of_le (by simp)
  have h2:ContDiffAt ℝ k g (f x):=by rw [hx];exact hg.of_le (by simp)
  have h3:∀i:ℕ,i≤k→‖iteratedFDeriv ℝ i g (f x)‖≤A:=by
    intro i hi
    let j:Fin 5:=⟨i,by omega⟩
    rw [hx]
    exact Finset.single_le_sum (f:=fun j:Fin 5=>‖iteratedFDeriv ℝ j.val g z‖)
      (fun _ _=>norm_nonneg _) (Finset.mem_univ j)
  have h4:=rawTopNativeLocalBothCompositionPrice432 f g x k h1 h2 A D h3
    (fun i h1 h2=>hJet i h1 (h2.trans hk4))
  have hfac:(k.factorial:ℝ)≤24:=by
    exact_mod_cast (Nat.factorial_le hk4)
  have hcap:(k.factorial:ℝ)*A≤C:=by
    calc
      _≤24*A:=mul_le_mul_of_nonneg_right hfac hA
      _≤C:=by dsimp [C];linarith
  have hpow:C≤C^k:=by
    simpa using pow_le_pow_right₀ hC hk1
  calc
    _≤(k.factorial:ℝ)*A*D^k:=h4
    _≤C^k*D^k:=mul_le_mul_of_nonneg_right (hcap.trans hpow) (pow_nonneg (by linarith) _)
    _=(C*D)^k:=(mul_pow C D k).symm

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeFixedOuterUniformPrice432
