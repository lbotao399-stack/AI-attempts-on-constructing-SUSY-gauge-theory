import ActualSameTagShade
/-! Actual selected even input bank, before separate mass extraction:
rooted signed lift and weighted complete matrix price. Candidate. -/
set_option autoImplicit false
noncomputable section
namespace YM.CF.Haro.Charged
open Function Filter Metric Fir Lattice Laurent Next.Free Bloch Finset Lat Stationary Rush Cube Scroll SU Drapes Fir Peaks Dial Paige Brace Vault Fock Tulip Font Spire Nacre Ember Pec
open scoped Topology ContDiff BigOperators InnerProductSpace ComplexConjugate NNReal ENNReal Matrix Matrix.Norms.L2Operator Kronecker MatrixOrder Classical
open Tap Hake Urn Yaw Levier Proa Rill Branch Laic Skye Precision Jet Scree
open YM.CF.Haro YM.CF.Scree.EvenSource
variable {n:Side}{P:RG.BudgetPoint}{h v:ℝ}
variable (F:RegBudget n)(S:Finset (Hub n))(b:Bool)
-- Same complete selected actual EvenPressB masks and charges. No mixed
-- StackL is used as a substitute for the same-charge input.
lemma sameShadeH (T:Hub n→ℝ)
    (p:∀ i∈S,EvenPressB P i (F i) h (T i))(u:∑ i∈S,T i≤v)(hp:0<h):
    (∑ i:Single n,rakeV (sameStackC F S b) P.power i)≤
      (2:ℝ)^(P.power+1)*v/h^2:=by
  let Q(x:Single n)(i:Hub n):=rakeV (samePair b (F i 1)) P.power x
  have hx(x:Single n):rakeV (sameStackC F S b) P.power x≤∑ i∈S,Q x i:=by
    unfold Q rakeV paidX sameStackC
    rw [sum_comm]
    apply sum_le_sum
    intro y _
    simp_rw [Matrix.sum_apply,←mul_sum]
    exact mul_le_mul_of_nonneg_left (norm_sum_le ..) (by unfold perk;positivity)
  have hq(i:Hub n)(hi:i∈S):∑ x:Single n,Q x i≤(2:ℝ)^(P.power+1)*T i/h^2:=by
    obtain ⟨k,hk,H,V⟩:=(p i hi).worth
    exact sameShade i (F i) b k hk (H 1) hp V
  apply (sum_le_sum (fun x _=>hx x)).trans
  rw [sum_comm]
  refine (sum_le_sum hq).trans ?_
  rw [←sum_div,←mul_sum]
  gcongr

lemma sameSilver (s:liveB S)(g:Cred F S)(T:Hub n→ℝ)
    (p:∀ i∈S,EvenPressB P i (F i) h (T i))(hp:0<h)
    (H:∑ i∈S,T i≤Fintype.card (Site n)*v):
    let A:=sameStackC F S b
    let I:=loft A
    Reads I (heroP A) ∧ A=love n (Rush.cart n I) ∧
      RailP P.power I ((4:ℝ)^P.power*((2:ℝ)^(P.power+1)*v/h^2)) ∧
      ∀ x:Single n,rakeV A P.power x≤(2:ℝ)^(P.power+1)*v/h^2:=by
  intro A I
  have ht:=sameStack_translation F S b s g
  have hs:=sameShadeH F S b T p H hp
  rw [show (2:ℝ)^(P.power+1)*(Fintype.card (Site n)*v)/h^2=
      Fintype.card (Site n)*((2:ℝ)^(P.power+1)*v/h^2) from by ring] at hs
  have hr:=daffSame A ht _ hs
  exact ⟨ladL A,(giftSame A ht).symm,tideP A _ _ hr,hr⟩
end YM.CF.Haro.Charged
