import ChargeLimit.FixedAction

/-! Products and adjoints on invariant vectors. Only the input vector
on the right is approximated in the proof of the product identity. -/
noncomputable section
open Paper Filter
open scoped Topology InnerProductSpace
namespace ChargeLimit.Vacua
open Physical
variable {T : QuantumTheory} (W : SectorBase T) [FiniteDimensional ℂ (Fixed W)]
    {A B D : Op T}

lemma action_adj (ha : LocalPoly A) (hd : LocalPoly D) (he : Adj A D)
    (x y : Fixed W) :
    ⟪action W D x,(y:T.H)⟫_ℂ = ⟪(x:T.H),action W A y⟫_ℂ := by
  obtain ⟨u,_,_,ht,hb,_⟩ := accessible W y A A ha ha
  have h := (tendsto_const_nhds (x:=action W D x)).inner (𝕜:=ℂ) ht
  refine tendsto_nhds_unique (h.congr' ?_) (action_limit W ha ht hb (x:T.H))
  exact Eventually.of_forall fun n => image W hd he.symm x (u n)

lemma action_product (ha : LocalPoly A) (hd : LocalPoly D) (he : Adj A D)
    (hb : LocalPoly B) (x y : Fixed W) :
    ⟪action W D x,action W B y⟫_ℂ = ⟪(x:T.H),action W (A*B) y⟫_ℂ := by
  obtain ⟨u,_,_,ht,h₁,h₂⟩ := accessible W y B (A*B) hb (ha.mul hb)
  refine tendsto_nhds_unique ((action_limit W hb ht h₁ (action W D x)).congr' ?_)
    (action_limit W (ha.mul hb) ht h₂ (x:T.H))
  exact Eventually.of_forall fun n => image W hd he.symm x (B (u n))

lemma action_displace (hb : LocalPoly B) (x : Fixed W) (a : X) :
    action W (displace (kinBase W) a B) x = (translations W).U a (action W B x) := by
  let V := kinBase W
  obtain ⟨D,_,hd⟩ := hb.adjoint V
  apply (image W (displace_local V a hb) (displace_adj V a hd) x).unique W
  intro p
  suffices h : ∀ u, ⟪(translations W).U a (action W B x),(act V a 1 u:T.H)⟫_ℂ =
      ⟪(x:T.H),(displace V a D (act V a 1 u):T.H)⟫_ℂ from by
    simpa only [act_undo] using h (undo V a 1 p)
  intro u
  rw [displace_act]
  change ⟪(translations W).U a (action W B x),(translations W).U a u⟫_ℂ =
    ⟪(x:T.H),(translations W).U a (D u)⟫_ℂ
  rw [LinearIsometryEquiv.inner_map_map,← (translations W).fixed_mem x a,
    LinearIsometryEquiv.inner_map_map]
  exact image W hb hd x u

end ChargeLimit.Vacua
