import ActualOldNativeAdjointWordTraceJet432
import ActualOldNativeBandTransportCompletePrice432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
  XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeGroupedPathPrice851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeSignedPathStokes948
open scoped BigOperators Matrix ENNReal Matrix.Norms.L2Operator
noncomputable section
local instance : NormedAlgebra ℝ Mat2 := NormedAlgebra.restrictScalars ℝ ℂ Mat2
set_option quotPrecheck false
variable {n:ℕ}[NeZero n]{Read:Type}
local notation "Spin" => ActualOldNativeSpinSite432 n
local notation "Pth" => ActualOldNativeBandPath432
local notation "E" => (Link n × Fin 3 → ℝ)
local notation "Uexp" => (fun (v:E) (e:Link n) => actualFrameExpGroup (fun c=>v (e,c)))
def actualOldNativeBandTransportLineDerivative432(F:LiftVector→Fin 4→Fin 4→ℂ)
    (v u:E)(cut:NativeSite n)(rm:Link n→List Read)(stride:ℕ)(a:ℝ)(k:ℕ):
    ActualCountableColorPath Spin Spin Read where
  Path _ _:=Pth
  coeff i j p c d:=iteratedDeriv k
    (fun t:ℝ=>(actualOldNativeBandTransport432 F (Uexp (v+t • u)) cut rm stride a).coeff i j p c d) 0
  lift i j p:=(actualOldNativeBandTransport432 F (Uexp v) cut rm stride a).lift i j p
  reads i j p:=(actualOldNativeBandTransport432 F (Uexp v) cut rm stride a).reads i j p
  weight i j p:=(actualOldNativeBandTransport432 F (Uexp v) cut rm stride a).weight i j p
  weight_nonneg i j p:=(actualOldNativeBandTransport432 F (Uexp v) cut rm stride a).weight_nonneg i j p
theorem actualOldNativeBandTransportLineDerivativeEntry432(F:LiftVector→Fin 4→Fin 4→ℂ)(R B C:ℝ)
    (hB:0<B)(hC:0<C)
    (hFrame:∀(v u:Fin 3→ℝ)(s:Bool),‖v‖≤R→‖u‖≤1→
      ‖deriv (fun t:ℝ=>if s then actualFrameExp (v+t • u) else star (actualFrameExp (v+t • u))) 0‖≤B ∧
      ‖iteratedDeriv 2 (fun t:ℝ=>if s then actualFrameExp (v+t • u) else star (actualFrameExp (v+t • u))) 0‖≤C)
    (v u:E)(hv:‖v‖≤R)(hu:‖u‖≤1)(cut:NativeSite n)(rm:Link n→List Read)(stride:ℕ)(a:ℝ)(ha:0≤a)
    (k:ℕ)(hk:k=1∨k=2)(i j:Spin)(p:Pth)(c d:Fin 3):
    let D:=actualOldNativeBandTransportLineDerivative432 F v u cut rm stride a k
    D.weight i j p*‖D.coeff i j p c d‖≤
      if endSigned i.1 (actualOldNativeBandRoute432 p)=j.1 then
        4*(B+C+B^2)*actualOldNativeBandFourierMoment432 F stride a i.2 j.2 p/24 else 0:=by
  let q:=actualOldNativeBandRoute432 p
  let scalar:=F p.1 i.2 j.2/24*actualOldNativeCutReadPhase432 cut (actualRouteReads i.1 q)
  let g:=fun t:ℝ=>actualOldNativeAdjointBlock432 (signedTransport (Uexp (v+t • u)) i.1 q) c d
  have h:=actualOldNativeDirectAdjointWordLineJet432 R B C hB hC hFrame v u hv hu i.1 q c d
  have hlen:0≤(q.length:ℝ):=by positivity
  have hjet:‖iteratedDeriv k g 0‖≤4*(B+C+B^2)*(1+(q.length:ℝ))^2:=by
    rcases hk with rfl|rfl
    · rw [iteratedDeriv_one]
      exact h.1.trans (by
        have hh:(q.length:ℝ)≤(1+(q.length:ℝ))^2:=by nlinarith [sq_nonneg (q.length:ℝ)]
        exact (mul_le_mul_of_nonneg_left hh (show 0≤2*B by positivity)).trans
          (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg B]) (sq_nonneg _)))
    · exact h.2.trans (by
        have hl1:(q.length:ℝ)≤(1+(q.length:ℝ))^2:=by nlinarith [sq_nonneg (q.length:ℝ)]
        have hl2:(q.length:ℝ)^2≤(1+(q.length:ℝ))^2:=by nlinarith
        have h1:=mul_le_mul_of_nonneg_left hl1 (show 0≤2*C by positivity)
        have h2:=mul_le_mul_of_nonneg_left hl2 (show 0≤4*B^2 by positivity)
        have h3:=mul_le_mul_of_nonneg_right (show 2*C+4*B^2≤4*(B+C+B^2) by nlinarith) (sq_nonneg (1+(q.length:ℝ)))
        nlinarith only [h1,h2,h3])
  by_cases he:endSigned i.1 q=j.1
  · change Real.exp _*‖iteratedDeriv k (fun t:ℝ=>
      (if endSigned i.1 q=j.1 then scalar • actualOldNativeAdjointBlock432 (signedTransport (Uexp (v+t • u)) i.1 q)
        else 0) c d) 0‖≤ if endSigned i.1 q=j.1 then _ else 0
    rw [if_pos he]
    simp only [if_pos he,Matrix.smul_apply,smul_eq_mul]
    rw [iteratedDeriv_const_mul_field,norm_mul]
    have hS:‖scalar‖=‖F p.1 i.2 j.2‖/24:=by
      unfold scalar
      rw [norm_mul,norm_div,actualOldNativeCutReadPhaseNorm432,mul_one]
      norm_num
    rw [hS]
    unfold actualOldNativeBandFourierMoment432
    have hw:Real.exp (a*stride*(q.length:ℝ))≤Real.exp (2*a*stride*(q.length:ℝ)):=by
      apply Real.exp_le_exp.mpr
      have h0:0≤a*(stride:ℝ)*(q.length:ℝ):=by positivity
      linarith
    exact (mul_le_mul hw (mul_le_mul_of_nonneg_left hjet (by positivity)) (by positivity) (Real.exp_nonneg _)).trans_eq (by
      dsimp [q];ring)
  · change Real.exp _*‖iteratedDeriv k (fun t:ℝ=>
      (if endSigned i.1 q=j.1 then scalar • actualOldNativeAdjointBlock432 (signedTransport (Uexp (v+t • u)) i.1 q)
        else 0) c d) 0‖≤ if endSigned i.1 q=j.1 then _ else 0
    simp only [if_neg he,Matrix.zero_apply]
    rcases hk with rfl|rfl <;> simp [iteratedDeriv_const]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeBandTransportLineDerivativeEntry432
