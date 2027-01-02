import ActualOldNativeAdjointWordTraceJet432
import ActualOldNativeBareHTPrice432
import ActualOldNativeFiniteOpLineJet432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeSignedPathStokes948
open scoped BigOperators Matrix Matrix.Norms.L2Operator
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
local instance : NormedAlgebra ℝ Mat2 := NormedAlgebra.restrictScalars ℝ ℂ Mat2
variable {n:ℕ}[NeZero n]
local notation "E" => (Link n × Fin 3 → ℝ)
local notation "Uexp" => (fun (v:E) (e:Link n) => actualFrameExpGroup (fun c=>v (e,c)))
theorem actualOldNativeBareShiftLineJetPrice432(R B C:ℝ)
    (hB:0<B)(hC:0<C)
    (hFrame:∀(v u:Fin 3→ℝ)(s:Bool),‖v‖≤R→‖u‖≤1→
      ‖deriv (fun t:ℝ=>if s then actualFrameExp (v+t • u) else star (actualFrameExp (v+t • u))) 0‖≤B ∧
      ‖iteratedDeriv 2 (fun t:ℝ=>if s then actualFrameExp (v+t • u) else star (actualFrameExp (v+t • u))) 0‖≤C)
    (v u:E)(hv:‖v‖≤R)(hu:‖u‖≤1)(cut:NativeSite n)(μ:Fin 4)(k:ℕ)(hk:k=1∨k=2):
    let D:Op n:=fun i j=>iteratedDeriv k (fun t:ℝ=>actualOldNativeBareCutShift432 cut (Uexp (v+t • u)) μ i j) 0
    let K:=4*(B+C+B^2)
    ActualOldNativeFiniteOpPrice432 D (3*K):=by
  classical
  let D:Op n:=fun i j=>iteratedDeriv k (fun t:ℝ=>actualOldNativeBareCutShift432 cut (Uexp (v+t • u)) μ i j) 0
  let K:=4*(B+C+B^2)
  have entry(i j:Slot n):‖D i j‖≤
      if j.1=advance i.1 μ ∧ i.2.1=j.2.1 then K else 0:=by
    let s:ℂ:=if toNativeSite i.1 μ=cut μ then -1 else 1
    have hs:‖s‖=1:=by unfold s;split <;> simp
    have h:=actualOldNativeDirectAdjointWordLineJet432 R B C hB hC hFrame v u hv hu i.1 [Sum.inl μ] i.2.2 j.2.2
    by_cases he:j.1=advance i.1 μ ∧ i.2.1=j.2.1
    · rw [if_pos he]
      change ‖iteratedDeriv k (fun t:ℝ=>actualOldNativeBareCutShift432 cut (Uexp (v+t • u)) μ i j) 0‖≤_
      have hF:(fun t:ℝ=>actualOldNativeBareCutShift432 cut (Uexp (v+t • u)) μ i j)=
        fun t:ℝ=>s*actualOldNativeAdjointBlock432 (signedTransport (Uexp (v+t • u)) i.1 [Sum.inl μ]) i.2.2 j.2.2:=by
        funext t
        simp only [actualOldNativeBareCutShift432,if_pos he,signedTransport,stepUnit,mul_one,actualOldNativeAdjointBlock432,s]
      rw [hF,iteratedDeriv_const_mul_field,norm_mul,hs,one_mul]
      rcases hk with rfl|rfl
      · rw [iteratedDeriv_one]
        exact h.1.trans (by dsimp [K];simp; nlinarith [sq_nonneg B])
      · exact h.2.trans (by dsimp [K];simp;nlinarith)
    · rw [if_neg he]
      have hF:(fun t:ℝ=>actualOldNativeBareCutShift432 cut (Uexp (v+t • u)) μ i j)=fun _=>0:=by
        funext t;simp [actualOldNativeBareCutShift432,if_neg he]
      change ‖iteratedDeriv k (fun t:ℝ=>actualOldNativeBareCutShift432 cut (Uexp (v+t • u)) μ i j) 0‖≤_
      rw [hF]
      rcases hk with rfl|rfl <;> simp [iteratedDeriv_const]
  constructor
  · intro i
    calc
      _≤∑j:Slot n,if j.1=advance i.1 μ ∧ i.2.1=j.2.1 then K else 0:=
        Finset.sum_le_sum (fun j _=>entry i j)
      _=_:=by
        rw [Fintype.sum_prod_type]
        rw [Finset.sum_eq_single (advance i.1 μ)]
        · simp only [true_and]
          rw [Fintype.sum_prod_type]
          rw [Finset.sum_eq_single i.2.1]
          · simp [Finset.sum_const,nsmul_eq_mul,K]
          · intro s _ hs;simp [Ne.symm hs]
          · simp [Finset.sum_const,nsmul_eq_mul,K]
        · intro y _ hy;simp [hy]
        · simp [Finset.sum_const,nsmul_eq_mul]
  · intro j
    calc
      _≤∑i:Slot n,if j.1=advance i.1 μ ∧ i.2.1=j.2.1 then K else 0:=
        Finset.sum_le_sum (fun i _=>entry i j)
      _=∑i:Slot n,if i.1=retreat j.1 μ ∧ i.2.1=j.2.1 then K else 0:=by
        apply Finset.sum_congr rfl
        intro i _
        have hh:j.1=advance i.1 μ ↔ i.1=retreat j.1 μ:=by
          constructor
          · intro h;rw [h,retreat_advance]
          · intro h;rw [h,advance_retreat]
        simp only [hh]
      _=_:=by
        rw [Fintype.sum_prod_type]
        rw [Finset.sum_eq_single (retreat j.1 μ)]
        · simp only [true_and]
          rw [Fintype.sum_prod_type]
          rw [Finset.sum_eq_single j.2.1]
          · simp [Finset.sum_const,nsmul_eq_mul,K]
          · intro s _ hs;simp [hs]
          · simp [Finset.sum_const,nsmul_eq_mul,K]
        · intro y _ hy;simp [hy]
        · simp [Finset.sum_const,nsmul_eq_mul,K]

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeBareShiftLineJetPrice432
