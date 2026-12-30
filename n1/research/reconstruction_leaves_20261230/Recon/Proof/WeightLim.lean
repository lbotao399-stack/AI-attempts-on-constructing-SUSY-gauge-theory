import Recon.Proof.WeightTools

/-!
# Weights of limits

The projection to the weight `(l, r)` is a finite combination of torus elements, so it passes to the limit.
-/

noncomputable section

open Filter GoT.Theory GoT.WardLib LatticeGap LatticeDag.Ring LatticeDag.RingSplit

namespace Recon.Free

theorem to_sum {M : Free} {T : GoT.Theory} {F : Frame M T} {N : ℕ} {σ : ℕ → ℕ} {ι : Type*} (s : Finset ι) {u : ι → ℕ → T.L} {v : ι → M.X N}
    (h : ∀ i, F.To N σ (u i) (v i)) : F.To N σ (fun n => ∑ i ∈ s, u i n) (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Frame.To.zero
  | insert a s has ih => simp only [Finset.sum_insert has]; exact (h a).add ih

theorem weightLim : WeightLim := by
  intro M T F h sp ro N σ B hσ hB inv l r none v ⟨b, hb, lim⟩ wv
  obtain ⟨S, S', a, a', one, wt⟩ := project sp ro N l r
  have k := to_sum S fun w => to_sum S' fun z => (h.rot (Sl2.dg w, Sl2.dg z) N σ b v hσ lim).smul (a w * a' z)
  have z := (k.congr (u' := fun _ => 0) fun i => none _ (Submodule.sum_mem _ fun w _ => Submodule.sum_mem _ fun z _ =>
    Submodule.smul_mem _ _ (inv _ _ _ (hb i))) (wt _ (hB (hb i)))).unique Frame.To.zero
  simp only [wv _ _, smul_smul, ← Finset.sum_smul] at z
  rwa [one, one_smul] at z

example : WeightLim := weightLim

end Recon.Free
