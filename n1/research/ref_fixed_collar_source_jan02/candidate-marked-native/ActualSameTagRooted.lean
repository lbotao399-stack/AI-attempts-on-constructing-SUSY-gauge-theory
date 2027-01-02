import ActualSameTagMoments
import YM.CF.Haro.Wind
/-! Contracting weighted row of a genuinely projected same-charge source.
Candidate proof - exact native replay pending. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace YM.CF.Haro.Charged
open Function Filter Metric Fir Lattice Laurent Next.Free Bloch Finset Lat Stationary Rush Cube Scroll SU Drapes Fir Peaks Dial Paige Brace Vault Fock Tulip Font Spire Nacre Ember Pec
open scoped Topology ContDiff BigOperators InnerProductSpace ComplexConjugate NNReal ENNReal Matrix Matrix.Norms.L2Operator Kronecker
open YM.CF.Tap YM.CF.Tap.Charged YM.CF.Haro
attribute [local instance] opCStarAlgebra
/-- No mixed projection or opposite-tag wing. -/
lemma groveSame (j m:ℕ)(e:Even j)(p:4≤j)(ht:2≤m)(u b:Bool):
    ∃ C:ℝ,0<C∧∀ {c f:Side}(G:Ratio c f)(ho:Odd G.count.val)(T:Script Male)
    (s:Use j G.count @T)(M:Male)(I:Cover→Pal)(k:ℝ),0≤k→ChargedMoments m I k→
    ∀ x:Single c,
    let V:=cwing b (fan G ho @T j u M [])
    let B:=Vᵀ*love f (Rush.cart f I)*V
    paidX (perk m x) (fun y:Single c=>B x y)≤ C*k/G.count.val:=by
  obtain ⟨a,U,v,c0,H⟩:=bluff j e (by omega) u
  obtain ⟨R,w,J⟩:=charged_giant j m e p ht u b
  let D:ℝ:= (max 1 ((a/(m+1))⁻¹))^m
  have hd:0<D:=by unfold D;positivity
  have hpoly(y:ℝ)(hy:0≤y):gum m y≤D*Real.exp (a*y):=by
    let r:=a/(m+1)
    have hr:0<r:=by positivity
    let F:=max 1 r⁻¹
    have hF:1≤F:=le_max_left ..
    have hY:y≤F*(r*y):=by
      rw [←mul_assoc]
      exact le_mul_of_one_le_left hy ((inv_le_iff_one_le_mul₀ hr).mp (le_max_right ..))
    have h₁:gum m y≤(F*Real.exp (r*y))^m:=by
      unfold gum
      exact pow_le_pow_left₀ (by positivity) (by nlinarith only [hY,Real.add_one_le_exp (r*y),mul_le_mul_of_nonneg_left (Real.add_one_le_exp (r*y)) (show 0≤F by positivity),hF]) _
    refine h₁.trans ?_
    rw [mul_pow,←Real.exp_nat_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_monotone
    unfold r
    field_simp
    nlinarith
  refine ⟨D*U*R,by positivity,fun {c f} G ho T s M I k hk Q x=>?_⟩
  intro V B
  let F:=fan G ho @T j u M []
  let Z:=love f (Rush.cart f I)*V
  have hn(i:Single f)(y:Single c):‖V i y‖=‖F i y‖:=by
    cases b <;> simp [V,F,cwing,Matrix.map_apply,norm_star]
  have hcol:∑ i:Single f,streak G m i x*‖V i x‖≤
      D*(U*((G.count.val:ℝ)^4*followV [] G.count)):=by
    simp_rw [hn]
    apply le_trans ?_ (mul_le_mul_of_nonneg_left ((H G ho @T s M).hip x) hd.le)
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro i _
    rw [←fan_s G ho @T j s e u M i x,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (hpoly (dish G i x) (Nat.cast_nonneg _)) (norm_nonneg _)
  have hrow(i:Single f):paidX (streak G m i) (fun y:Single c=>Z i y)≤R*k*lace 2 G.count:=
    J G ho T s M I k Q i
  have hmul:B=Vᵀ*Z:=by unfold B Z;rw [Matrix.mul_assoc]
  rw [hmul]
  unfold paidX
  simp_rw [Matrix.mul_apply]
  calc
    _ ≤ ∑ i:Single f,(streak G m i x*‖V i x‖)*
       (∑ y:Single c,streak G m i y*‖Z i y‖):=by
       simp_rw [Finset.mul_sum]
       rw [sum_comm]
       apply sum_le_sum
       intro y _
       refine (mul_le_mul_of_nonneg_left (norm_sum_le ..) (by unfold perk;positivity)).trans ?_
       rw [Finset.mul_sum]
       apply sum_le_sum
       intro i _
       rw [norm_mul,Matrix.transpose_apply]
       exact (mul_le_mul_of_nonneg_right (sting m G x y i) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq (by ring)
    _ ≤ ∑ i:Single f,(streak G m i x*‖V i x‖)*(R*k*lace 2 G.count):=by
       apply sum_le_sum
       intro i _
       exact mul_le_mul_of_nonneg_left (hrow i) (by positivity)
    _ ≤ (D*(U*((G.count.val:ℝ)^4*followV [] G.count)))*(R*k*lace 2 G.count):=by
       rw [←Finset.sum_mul]
       exact mul_le_mul_of_nonneg_right hcol (by unfold lace;positivity)
    _ = _:=by
       unfold followV lace
       have hL:0<(G.count.val:ℝ):=side_pos _
       field_simp
       rw [Real.sq_sqrt hL.le]
       ring
end YM.CF.Haro.Charged
