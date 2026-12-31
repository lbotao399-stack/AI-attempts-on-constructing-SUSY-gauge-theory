import ChargeLimit.InvariantVectors

/-! Commuting compressed matrix coefficients on individual domain
vectors. No finite-rank assumption is needed. Of the two invariant
vectors, only the one on the right needs simultaneous approximants. -/
noncomputable section
open Paper Filter
open scoped Topology InnerProductSpace
namespace ChargeLimit.Vacua
open Physical
variable {T : QuantumTheory} (W : SectorBase T) {A B D E : Op T}
    {c d e f x y : T.H} {p q : Bool} {r s : ℝ}

include W

lemma accessible_image (hx : x ∈ Accessible T) (ha : LocalPoly A) (hd : Adj A D) :
    ∃ c, Image D x c := by
  obtain ⟨_,_,_,hu,hb,_⟩ := hx A A ha ha
  exact exists_image W hd hu hb

lemma Image.limit {C : ℝ} {u : ℕ → T.domain}
    (hc : Image D x c) (hd : Adj A D)
    (ht : Tendsto (fun n => (u n:T.H)) atTop (𝓝 x)) (hb : ∀ n, ‖(A (u n):T.H)‖ ≤ C)
    (w : T.H) : Tendsto (fun n => ⟪w,(A (u n):T.H)⟫_ℂ) atTop (𝓝 ⟪w,c⟫_ℂ) := by
  simpa only [star_inner_eq] using (weak_image W hd ht hb hc w).star

lemma Image.swap (hy : y ∈ Accessible T) (ha : LocalPoly A) (hD : Adj A D)
    (hb : LocalPoly B) (hE : Adj B E) (hs : Swap p q A B)
    (hd : Image A x d) (he : Image B x e) (hc : Image D y c) (hf : Image E y f) :
    ⟪d,f⟫_ℂ = sign (p && q) * ⟪e,c⟫_ℂ := by
  obtain ⟨u,_,_,ht,h₁,h₂⟩ := hy B A hb ha
  refine tendsto_nhds_unique ((hf.limit W hE ht h₁ d).congr' ?_)
    ((hc.limit W hD ht h₂ e).const_mul _)
  refine Eventually.of_forall fun n => ?_
  dsimp only
  rw [hd (B (u n)),he (A (u n)),← Module.End.mul_apply A B,hs,
    LinearMap.smul_apply,Submodule.coe_smul,inner_smul_right]
  rfl

lemma Image.displaced {v : Fixed W} (hc : Image D v c) (a : X) :
    Image (displace (kinBase W) a D) v ((translations W).U a c) := by
  let V := kinBase W
  intro p
  suffices h : ∀ u, ⟪(translations W).U a c,(act V a 1 u:T.H)⟫_ℂ =
      ⟪(v:T.H),(displace V a D (act V a 1 u):T.H)⟫_ℂ from by
    simpa only [act_undo] using h (undo V a 1 p)
  intro u
  rw [displace_act]
  change ⟪(translations W).U a c,(translations W).U a u⟫_ℂ =
    ⟪(v:T.H),(translations W).U a (D u)⟫_ℂ
  rw [LinearIsometryEquiv.inner_map_map,← (translations W).fixed_mem v a,
    LinearIsometryEquiv.inner_map_map]
  exact hc u

lemma Image.compressed {u v : Fixed W} (hv : (v:T.H) ∈ Accessible T)
    (ha : LocalAt T 0 r p A) (hD : Adj A D) (hb : LocalAt T 0 s q B) (hE : Adj B E)
    (hd : Image A u d) (he : Image B u e) (hc : Image D v c) (hf : Image E v f) :
    ⟪project W d,project W f⟫_ℂ = sign (p && q) * ⟪project W e,project W c⟫_ℂ := by
  let V := kinBase W
  have hA : LocalPoly A := ⟨_,_,ha⟩
  have hB : LocalPoly B := ⟨_,_,hb⟩
  change ⟪(translations W).P d,(translations W).P f⟫_ℂ =
    _ * ⟪(translations W).P e,(translations W).P c⟫_ℂ
  rw [(translations W).P_inner,(translations W).inner_P c ((translations W).P e)]
  apply (translations W).two_coefficients (x:=f) (y:=e) (a:=far)
  intro b
  filter_upwards [distant_swap V ha hb b] with t ht
  exact Image.swap W hv hA hD (displace_local V _ hB)
    (displace_adj V _ hE) ht hd (he.displaced W _) hc (hf.displaced W _)

end ChargeLimit.Vacua
