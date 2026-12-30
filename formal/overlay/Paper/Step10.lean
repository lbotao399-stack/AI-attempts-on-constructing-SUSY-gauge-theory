import Paper.Flow

/-! # Step 10: one complete step -/
noncomputable section
set_option maxRecDepth 3000
namespace Paper
open YM YM.CF YM.CF.Py YM.CF.Py.Rate YM.CF.Py.Rate.LocalLimit YM.CF.Vale YM.CF.Scree YM.CF.Skye YM.CF.Fock YM.Tree Filter Finset
open YM.Push.SectorMeasure (Chi)
open scoped Topology Matrix.Norms.L2Operator
namespace Ladder
variable {P : Setting} {m : ℕ+} {k : ℕ} (H : Ladder P m k)

lemma can : (ActualSpine H.month H.fits.1 H.loom H.freq k).Can P.J Chi.canonical H.month :=
  ⟨H.fits.1,H.fits.2,H.smooth,H.freqs,fun i => (H.regular i).1,fun i => (H.regular i).2⟩

/-- The rule for the step from scale `j+1` to scale `j`. It is the same for all lattices. -/
def rule (j : ℕ) := P.P _ _ ((ActualSpine H.month H.fits.1 H.loom H.freq k).address j) (P.expected j) (H.month.a j) (H.month.a (j+1))

lemma certified {j : ℕ} (hj : j<k) :
    Certified P.V P.U P.W P.J Chi.canonical P.h (P.expected j) (H.month.a j) (H.month.a (j+1)) (P.R0 (P.expected j)) (P.δ (P.expected j)) (P.C (P.expected j))
      ((ActualSpine H.month H.fits.1 H.loom H.freq k).address j) (H.rule j) :=
  P.H.provides _ _ _ _ _ _ (H.late.1.trans (Vale.crown ..)) (H.can.request j hj)

/-- The parameters after the step, as a function of the parameters before the step. -/
def next (j : ℕ) (c : Couplings (H.side (j+1))) : Couplings (H.side j) where
  beta := c.beta+H.oneLoop j-(H.rule j).posted c.beta (c.interaction,c.large)
  interaction := ((H.rule j).realArr c.beta (c.interaction,c.large)).1
  large := ((H.rule j).realArr c.beta (c.interaction,c.large)).2
  constant := (H.rule j).offset c.beta (c.interaction,c.large) c.constant
/-- The change of the normalization of the gluino. -/
def rescaling (j : ℕ) (c : Couplings (H.side (j+1))) : Haro.SpaceM := (H.rule j).wave c.beta (c.interaction,c.large)

lemma expected_step (j : ℕ) : P.expected (j+1)=P.expected j+billX P.R.L := hat_step j

include H in
lemma allowed {j : ℕ} {β : ℝ} (h : 53/100*P.expected (j+1) ≤ β ∧ β ≤ 7/4*P.expected (j+1)) : enters (P.expected j+billX P.R.L) β := by
  rw [← expected_step]
  refine ⟨h.1,h.2,?_⟩
  have e : 1 ≤ P.expected (j+1) := H.late.2.trans (Vale.crown ..)
  rw [Complex.ofReal_im,abs_zero]
  unfold strip
  positivity

lemma block (j : ℕ) (c : Couplings (H.side (j+1))) (w : Haro.SpaceM) (V : Orbit (H.side j)) :
    H.blockStep j c.beta w (H.density (j+1) c) V=
      stove P.U (H.loom j) (H.action (j+1) c) (H.loom (j+1)) (apt m P.block P.R.L j) (P.V.L.op (k-1-j) (kint m P.block P.R.L j)) Chi.canonical P.J.d w.val V := rfl

lemma input {j : ℕ} (hj : j<k) (c : Couplings (H.side (j+1))) :
    ((ActualSpine H.month H.fits.1 H.loom H.freq k).address j).buildIn P.V (H.month.a (j+1)) c.beta (c.interaction,c.large) c.constant=H.action (j+1) c := by
  have e : k-1-j=k-(j+1) := by omega
  change (⟨_,P.V.L.path (k-1-j),_,_,_,_,_,_,_⟩ : GramM (H.side (j+1)))=⟨_,P.V.L.path (k-(j+1)),_,_,_,_,_,_,_⟩
  rw [e]
  rfl

lemma output {j : ℕ} (hj : j<k) (c : Couplings (H.side (j+1))) :
    (H.rule j).output P.V ((ActualSpine H.month H.fits.1 H.loom H.freq k).address j) (H.month.a j) c.beta (c.interaction,c.large) c.constant=H.action j (H.next j c) := by
  have e : k-1-j+1=k-j := by omega
  change (⟨_,P.V.L.path (k-1-j+1),_,_,_,_,_,_,_⟩ : GramM (H.side j))=⟨_,P.V.L.path (k-j),_,_,_,_,_,_,_⟩
  rw [e]
  rfl
end Ladder

namespace Setting
variable (P : Setting)
lemma step_pos : 0 < billX P.R.L := mul_pos (Gauge.slopeConstant_pos Thera.yet_one) (Real.log_pos (by exact_mod_cast (show 1<P.R.L.val by have := P.V.tallX; omega)))
lemma expected_large : Tendsto P.expected atTop atTop :=
  tendsto_atTop_add_const_left atTop _ (tendsto_natCast_atTop_atTop.atTop_mul_const P.step_pos)
/-- The bound of the error of the coupling in a step tends to zero with increasing scale. -/
lemma error_zero : Tendsto (fun j => P.δ (P.expected j)) atTop (𝓝 0) := (Chill_v.spine_a P.app.post).comp P.expected_large
end Setting

/-- **Step 10.** Take parameters at scale `j+1` whose coupling is between 0.53 and 1.75 times the expected one and whose interaction and large fields are at most `3 * smallness j`.
Then `next j c` gives the density after one block step exactly, for almost every gauge field, up to the normalization of the gluino. The new interaction and large fields are at most
`smallness j / 1000`. The coupling changes by the contribution of the quadratic fluctuations, up to a small error. The change of the normalization is bounded, and the
constant changes by at most a bound times the number of sites.
The second part compares two sets of parameters. If their interactions differ by `a` and their couplings by `b`, both in natural units, then the new interactions differ by at most `(a+b)/4`.
The last part says that the error of the coupling tends to zero with increasing scale. -/
theorem step10 (P : Setting) (m : ℕ+) (k : ℕ) (H : Ladder P m k) (j : ℕ) (hj : j<k) :
    (∀ c : Couplings (H.side (j+1)), 53/100*P.expected (j+1) ≤ c.beta ∧ c.beta ≤ 7/4*P.expected (j+1) → H.IsSmall (j+1) (3*P.smallness j) c →
      (∀ᵐ V ∂city (H.side j), H.density j (H.next j c) V=H.blockStep j c.beta (H.rescaling j c) (H.density (j+1) c) V) ∧
      H.IsSmall j (P.smallness j/1000) (H.next j c) ∧
      |(H.next j c).beta-(c.beta+H.oneLoop j)| ≤ P.δ (P.expected j) ∧
      ‖H.rescaling j c‖ ≤ P.R0 (P.expected j) ∧
      |(H.next j c).constant.re-c.constant.re| ≤ P.C (P.expected j)*sites (H.side j)) ∧
    (∀ (c c' : Couplings (H.side (j+1))) (a b : ℝ), 0 ≤ a → 0 ≤ b →
      (∀ t ∈ ({c,c'} : Set (Couplings (H.side (j+1)))), 54/100*P.expected (j+1) ≤ t.beta ∧ t.beta ≤ 173/100*P.expected (j+1) ∧
        H.IsSmall (j+1) (P.smallness (j+1)/1000) t) →
      H.Close (j+1) (P.smallness (j+1)*a) c c' → |c.beta-c'.beta| ≤ strip (P.expected (j+1))*b →
      H.Close j (P.smallness j*((a+b)/4)) (H.next j c) (H.next j c') ∧
      |((H.next j c).beta-c.beta)-((H.next j c').beta-c'.beta)| ≤ 100*P.δ (P.expected j)*(a+b)) ∧
    Tendsto (fun i => P.δ (P.expected i)) atTop (𝓝 0) := by
  have S := H.certified hj
  refine ⟨fun c hc s => ?_,fun c c' a b ha hb hv hl hβ => ?_,P.error_zero⟩
  · have e := H.allowed hc
    obtain ⟨h1,h2,h3,-,h4,h5⟩ := S.real c.beta (c.interaction,c.large) c.constant e s
    obtain ⟨⟨b1,-⟩,b2⟩ := S.cost c.beta ((c.interaction,c.large),0) e ⟨s,Charged.zero.mono (Cost.nonneg s.toCost P.height)⟩
    refine ⟨?_,b1,?_,h3,h5⟩
    · refine (ae_fleet (H.regular j).2).mono fun V hV => ?_
      rw [H.block]
      have w := h4 V hV
      rw [H.input hj c,H.output hj c] at w
      exact w
    · have q : (H.next j c).beta-(c.beta+H.oneLoop j)=-(H.rule j).posted c.beta (c.interaction,c.large) := by
        unfold Ladder.next
        ring
      rw [q,abs_neg]
      exact (Complex.abs_re_le_norm _).trans b2
  · have q := S.stars a b c.beta c'.beta (c.interaction,c.large) (c'.interaction,c'.large) ?_ ha hb ?_ ?_
    · refine ⟨q.1,?_⟩
      have r : ((H.next j c).beta-c.beta)-((H.next j c').beta-c'.beta)=-((H.rule j).posted c.beta (c.interaction,c.large)-(H.rule j).posted c'.beta (c'.interaction,c'.large)) := by
        unfold Ladder.next
        ring
      rw [r,abs_neg]
      exact q.2
    · have E : ∀ x : Couplings (H.side (j+1)), 54/100*P.expected (j+1) ≤ x.beta ∧ x.beta ≤ 173/100*P.expected (j+1) ∧
          H.IsSmall (j+1) (P.smallness (j+1)/1000) x → entersReal (P.expected j+billX P.R.L) x.beta ∧
          Charged (H.month.a (j+1)) (H.gluino.Q (j+1)) P.K.j P.R.L.val P.h (dleaf P.R.L (P.expected j+billX P.R.L)/1000) (x.interaction,x.large) := by
        rintro x ⟨p,q,r⟩
        rw [← Ladder.expected_step]
        exact ⟨⟨p,q⟩,r⟩
      rintro t (rfl|rfl)
      · exact E c (hv c (by simp))
      · exact E c' (hv c' (by simp))
    · rw [← Ladder.expected_step]; exact hl
    · rw [← Ladder.expected_step]; exact hβ
end Paper
