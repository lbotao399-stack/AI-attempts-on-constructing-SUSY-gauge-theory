import ActualSameTagRooted
/-! Actual Haro same-tag support truncation. No opposite-tag wing. Candidate. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace YM.CF.Haro.Charged
open Function Filter Metric Fir Lattice Laurent Next.Free Bloch Finset Lat Stationary Rush Cube Scroll SU Drapes Fir Peaks Dial Paige Brace Vault Fock Tulip Font Spire Nacre Ember Pec
open scoped Topology ContDiff BigOperators InnerProductSpace ComplexConjugate NNReal ENNReal Matrix Matrix.Norms.L2Operator Kronecker MatrixOrder Classical
attribute [local instance] opCStarAlgebra
open Tap Hake Urn Yaw Levier Proa Rill Branch Laic
open YM.CF.Haro
variable {c f:Side}(m:ℕ)(G:Ratio c f)(ho:Odd G.count.val)
variable {t:ℝ}(Y:cro G t)(W:Meter TailB G t)
variable (F:Op (Single f))(tag:Bool)
def saltSame(i j:Finset (Support (More f))):Op (Single c):=
  if tag then (cops G Y W i true)ᴴ*F*((cops G Y W j true).map star)
  else (cops G Y W i false)ᵀ*F*cops G Y W j false
def finiteSame(J:Finset (Support (More f))):Op (Single c):=
  ∑ i∈J,∑ j∈J,
    if tag then (openQ G Y W i true)ᴴ*F*((openQ G Y W j true).map star)
    else (openQ G Y W i false)ᵀ*F*openQ G Y W j false
lemma same_sum (J:Finset (Support (More f))):
    finiteSame G Y W F tag J=saltSame G Y W F tag J J:=by
  cases tag <;> simp only [finiteSame,saltSame,if_true,if_false,cops,
    Matrix.conjTranspose_sum,Matrix.transpose_sum,Matrix.mul_sum,Matrix.sum_mul,
    Matrix.map_sum] <;> rw [sum_comm]
variable {a b C K R:ℝ}{n' l k:ℕ}
variable (g:∀ x:Single f,paidX (perk m x) (fun y=>F x y)≤K)
variable (X:∀ i:TailB,Support (More f)→Toll (Iota G))
variable (p:∀ i D,Suite (badge _) (pinH G t true) (pinH G t false) D (X i D) (W i D))
variable (V':∀ i,incline (hall G t) n' R (fun _=>C) b (X i))
variable (u':0≤R)(hb:3*a≤b)(hp:0<a)(he:a≤1)(hx:0≤K)(hk:0≤C)
lemma sameColumn (J:Finset (Support (More f)))(hJ:∀ v∈J,l≤v.card)(x:Single c):
    ∑ y:Single f,streak G m y x*‖cops G Y W J tag y x‖≤mintY m (a:=a)(C:=C) l:=by
  apply (sum_le_sum (fun y (_:y∈(univ:Finset (Single f)))=>
    reachV m G ho Y W X p V' u' hb hp he J tag y x l hJ)).trans
  unfold mintY
  rw [←sum_mul,←Finset.mul_sum]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (coin_r G hp x) (by unfold frost polV;positivity)) hk
lemma sameRow (J:Finset (Support (More f)))(hJ:∀ v∈J,l≤v.card)(x:Single f):
    ∑ y:Single c,streak G m x y*‖cops G Y W J tag x y‖≤mintY m (a:=a)(C:=C) l:=by
  apply (sum_le_sum (fun y (_:y∈(univ:Finset (Single c)))=>
    reachV m G ho Y W X p V' u' hb hp he J tag x y l hJ)).trans
  unfold mintY
  rw [←sum_mul,←Finset.mul_sum]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (coin_l G hp x) (by unfold frost polV;positivity)) hk
lemma sameProwl (I J:Finset (Support (More f)))(hI:∀ v∈I,l≤v.card)
    (hJ:∀ v∈J,k≤v.card)(x:Single c):
    paidX (perk m x) (fun y=>saltSame G Y W F tag I J x y)≤
      mintY m (a:=a)(C:=C) l*((2:ℝ)^m*(K*mintY m (a:=a)(C:=C) k)):=by
  have hR:0≤mintY m (a:=a)(C:=C) k:=by
    unfold mintY frost lurch polV
    have :=Push.Uniform.count_pos hp
    positivity
  cases tag
  · unfold saltSame
    change paidX _ (fun y=> ((cops G Y W I false)ᵀ*F*cops G Y W J false) x y)≤_
    rw [show (cops G Y W I false)ᵀ=((cops G Y W I false).map star)ᴴ from by ext; simp]
    apply leaven m G F g _ _ _ _ x hR hx
    · intro y
      simpa only [Matrix.map_apply,norm_star] using sameColumn m G ho Y W false X p V' u' hb hp he hk I hI y
    · exact fun y=>sameRow m G ho Y W false X p V' u' hb hp he hk J hJ y
  · unfold saltSame
    apply leaven m G F g _ _ _ _ x hR hx
    · exact fun y=>sameColumn m G ho Y W true X p V' u' hb hp he hk I hI y
    · intro y
      simpa only [Matrix.map_apply,norm_star] using sameRow m G ho Y W true X p V' u' hb hp he hk J hJ y

lemma sameWindy (J:Finset (Support (More f)))(hJ:∀ v:Support (More f),v∉J→l≤v.card)
    (x:Single c):
    paidX (perk m x) (fun y=>finiteSame G Y W F tag J x y-
      finiteSame G Y W F tag univ x y)≤
      2*mintY m (a:=a)(C:=C) l*((2:ℝ)^m*(K*mintY m (a:=a)(C:=C) 0)):=by
  let U:=univ\J
  have hv(v):cops G Y W univ v=cops G Y W U v+cops G Y W J v:=by
    unfold cops U
    rw [Finset.sum_sdiff (subset_univ _)]
  have hdiff:finiteSame G Y W F tag J-finiteSame G Y W F tag univ=
      -(saltSame G Y W F tag U J+saltSame G Y W F tag univ U):=by
    rw [same_sum,same_sum]
    cases tag <;> simp only [saltSame,if_true,if_false] <;>
      simp_rw [hv,Matrix.conjTranspose_add,Matrix.transpose_add,
        Matrix.map_add,Matrix.add_mul,Matrix.mul_add] <;> abel
  have hrow:(fun y=>finiteSame G Y W F tag J x y-finiteSame G Y W F tag univ x y)=
      -(fun y=>saltSame G Y W F tag U J x y+saltSame G Y W F tag univ U x y):=by
    ext y
    simpa using Matrix.ext_iff.mp hdiff x y
  rw [hrow,p_negative]
  have hU(i)(hi:i∈U):l≤i.card:=hJ i (mem_sdiff.mp hi).2
  refine ((p_sum (H:=perk m x) (fun y=>by unfold perk;positivity) _ _).trans
      (add_le_add
        (sameProwl m G ho Y W F tag g X p V' u' hb hp he hx hk U J hU (fun _ _=>Nat.zero_le _) x)
        (sameProwl m G ho Y W F tag g X p V' u' hb hp he hx hk univ U (fun _ _=>Nat.zero_le _) hU x))).trans ?_
  exact le_of_eq (by ring)
end YM.CF.Haro.Charged
