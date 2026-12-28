import XuGap.AngularCover
noncomputable section
open Filter Topology Real Set
open scoped SchwartzMap InnerProductSpace
namespace XuGap
variable {Y:Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y] {m n:ℕ}
 (A:ℝ→ℝ→ℝ→SpinSlots m n→ₗ[ℂ](Momentum→Y))
 (hReg:∀ E s L:ℝ,0<E→0<s→0<L→∀ v,RegularBand (A E s L v))
 (scale:ℝ→ℝ→ℝ→ℝ)
 (χ:CompactTransfer) (ho:0∉tsupport χ.f)
 (hExt:∀ (g:CompactTransfer),tsupport g.f⊆tsupport χ.f→∀ z:ℂ,
      (∀ k∈tsupport g.f,⟪k,nullChart z⟫_ℝ≠0)→∃ C:ℝ,0≤C∧∀ s L:ℝ,0<s→0<L→
      ∀ᶠ E:ℝ in 𝓝[>] 0,‖shellRead g.test (E*s) (A E s L (extremal m n z))‖≤C*scale E s L)
omit [CompleteSpace Y] in
include hReg ho hExt in
theorem actualAngular_eventual (v:SpinSlots m n):
    ∃ C:ℝ,0≤C∧∀ s L:ℝ,0<s→0<L→
      ∀ᶠ E:ℝ in 𝓝[>] 0,‖shellRead χ.test (E*s) (A E s L v)‖≤C*scale E s L:=by
  obtain ⟨r,g,S,hg,he⟩:=angular_cover m n χ ho
  choose c hc using fun i=>(S i).spans v
  have h (i:Fin r) (j:Fin (m*n)):=hExt (g i) (fun _ h=>(hg i h).1) ((S i).z j)
    (fun k hk=>Set.mem_iInter.mp ((hg i hk).2) j)
  choose C hC hB using h
  refine ⟨∑ i,∑ j,‖c i j‖*C i j,by exact Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun j _=>mul_nonneg (norm_nonneg _) (hC i j))),fun s L hs hL=>?_⟩
  have hh:∀ᶠ E:ℝ in 𝓝[>] 0,∀ i j,‖shellRead (g i).test (E*s) (A E s L (extremal m n ((S i).z j)))‖≤C i j*scale E s L:=by
    apply eventually_all.2
    intro i
    apply eventually_all.2
    intro j
    exact hB i j s L hs hL
  filter_upwards [self_mem_nhdsWithin,hh] with E hE h
  have hE':0<E:=hE
  rw [shellRead_pieces (hReg E s L hE' hs hL v) (E*s) χ g he, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _=>?_)
  exact extremal_estimate (hc i) (spinRead (A E s L) (hReg E s L hE' hs hL) (g i) (E*s))
    (K:=C i) (M:=scale E s L) (fun j=>h i j)
#print axioms XuGap.actualAngular_eventual
end XuGap
