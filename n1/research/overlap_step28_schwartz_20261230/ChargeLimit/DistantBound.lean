import ChargeLimit.SpacelikeMove

/-! Boundedness of a local polynomial on the distant translates of
another local polynomial applied to the vacuum. The square of the
first polynomial has even parity. No operator norm estimate is used. -/
noncomputable section
open Paper Filter
open scoped InnerProductSpace
namespace ChargeLimit.Vacua
open Physical Spectrum
variable {T : QuantumTheory} {p q : Bool} {r s : ℝ} {A B : Op T}

def far (t : ℝ) := point (t • right)

lemma distant_swap (V : Kinematics T) (ha : LocalAt T 0 r p A)
    (hb : LocalAt T 0 s q B) (b : X) :
    ∀ᶠ t in atTop, Swap p q A (displace V (far t+b) B) := by
  let d := max 1 (max r (s+‖b‖))
  have hd : 0 < d := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  have ha' : LocalAt T 0 d p A := ha.mono ((le_max_left ..).trans (le_max_right ..))
  filter_upwards [eventually_ge_atTop (6*d)] with t ht
  apply ha'.swap V hd (b:=t • right)
  · simpa only [zero_sub,norm_neg] using ht.trans (norm_right t)
  exact (local_displace V (t • right) b hb).mono ((le_max_right ..).trans (le_max_right ..))

lemma displace_local (V : Kinematics T) (x : X) (h : LocalPoly B) :
    LocalPoly (displace V x B) := by
  obtain ⟨p,r,hr⟩ := h
  exact ⟨p,r+‖x‖,by simpa only [point_zero,zero_add] using local_displace V 0 x hr⟩

theorem distant_bound (V : Kinematics T) (ha : LocalPoly A) (hb : LocalPoly B) :
    ∃ C : ℝ, ∀ b, ∀ᶠ t in atTop, ‖(A (act V (far t+b) 1 (B (vacuum V))):T.H)‖ ≤ C := by
  obtain ⟨p,r,hr⟩ := ha
  obtain ⟨q,s,hs⟩ := hb
  obtain ⟨D,hD,hd⟩ := local_adjoint V hr
  obtain ⟨E,_,he⟩ := local_adjoint V hs
  let v := vacuum V
  have hl : LocalAt T 0 r false (D*A) := by simpa using hD.mul hr
  refine ⟨Real.sqrt (‖(E (B v):T.H)‖ * ‖(D (A v):T.H)‖),fun b => ?_⟩
  filter_upwards [distant_swap V hl hs b] with t ht
  let x := far t+b
  let F := displace V x B
  have hc : (D*A)*F = F*(D*A) := by simpa [Swap,sign,F,x] using ht
  have hn : ‖(A (act V x 1 (B v)):T.H)‖^2 =
      (⟪(act V x 1 (E (B v)):T.H),(D (A v):T.H)⟫_ℂ).re := by
    rw [← inner_self_eq_norm_sq (𝕜:=ℂ),hd.symm,← Module.End.mul_apply D A]
    have hf : F v = act V x 1 (B v) := displace_vac V x B
    rw [← hf,← Module.End.mul_apply (D*A) F,hc,Module.End.mul_apply F (D*A),← displace_adj V x he]
    rw [hf,displace_act]
    rfl
  apply Real.le_sqrt_of_sq_le
  rw [hn]
  exact (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans_eq
    (congrArg (· * _) ((T.poincare x 1).norm_map _)))

end ChargeLimit.Vacua
