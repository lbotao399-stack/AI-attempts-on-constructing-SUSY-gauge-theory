import ActualOldNativeDirectSignedWordExpOpSmooth432
import ActualNativeFiniteOrderedProductJetCap432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
  XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualU1GaugeAdmissionU01
open scoped Matrix BigOperators Matrix.Norms.L2Operator
noncomputable section
variable {n:ℕ}[NeZero n]
local notation "E" => (Link n × Fin 3 → ℝ)
local notation "Uexp" => (fun (v:E) (e:Link n) => actualFrameExpGroup (fun c => v (e,c)))
local instance : NormedAlgebra ℝ Mat2 := NormedAlgebra.restrictScalars ℝ ℂ Mat2
theorem actualOldNativeDirectStepLineJet432(R B C:ℝ)
    (hB:0<B)(hC:0<C)
    (hFrame:∀(v u:Fin 3→ℝ)(s:Bool),‖v‖≤R→‖u‖≤1→
      ‖deriv (fun t:ℝ=>if s then actualFrameExp (v+t • u) else star (actualFrameExp (v+t • u))) 0‖≤B ∧
      ‖iteratedDeriv 2 (fun t:ℝ=>if s then actualFrameExp (v+t • u) else star (actualFrameExp (v+t • u))) 0‖≤C)
    (v u:E)(hv:‖v‖≤R)(hu:‖u‖≤1)(x:Site n)(s:Step):
    ‖deriv (fun t:ℝ=>fundamental (stepUnit (Uexp (v+t • u)) x s)) 0‖≤B ∧
    ‖iteratedDeriv 2 (fun t:ℝ=>fundamental (stepUnit (Uexp (v+t • u)) x s)) 0‖≤C:=by
  have hR:0≤R:=(norm_nonneg _).trans hv
  have heV(e:Link n):‖(fun c:Fin 3=>v (e,c))‖≤R:=
    (pi_norm_le_iff_of_nonneg hR).mpr (fun c=>(norm_le_pi_norm v (e,c)).trans hv)
  have heU(e:Link n):‖(fun c:Fin 3=>u (e,c))‖≤1:=
    (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun c=>(norm_le_pi_norm u (e,c)).trans hu)
  rcases s with j|j
  · have h := hFrame (fun c=>v ((x,j),c)) (fun c=>u ((x,j),c)) true
      (heV (x,j)) (heU (x,j))
    have he(t:ℝ):((fun c:Fin 3=>v ((x,j),c))+t • (fun c:Fin 3=>u ((x,j),c)))=
      (fun c=>(v+t • u) ((x,j),c)):=by funext c;rfl
    simpa only [if_true,stepUnit,actualFrameExpGroupMatrix,he] using h
  · have h := hFrame (fun c=>v ((retreat x j,j),c)) (fun c=>u ((retreat x j,j),c)) false
      (heV (retreat x j,j)) (heU (retreat x j,j))
    have he(t:ℝ):((fun c:Fin 3=>v ((retreat x j,j),c))+t • (fun c:Fin 3=>u ((retreat x j,j),c)))=
      (fun c=>(v+t • u) ((retreat x j,j),c)):=by funext c;rfl
    simpa only [Bool.false_eq_true,if_false,stepUnit,fund_inv,actualFrameExpGroupMatrix,he] using h
theorem actualOldNativeDirectWordLineJet432(R B C:ℝ)
    (hB:0<B)(hC:0<C)
    (hFrame:∀(v u:Fin 3→ℝ)(s:Bool),‖v‖≤R→‖u‖≤1→
      ‖deriv (fun t:ℝ=>if s then actualFrameExp (v+t • u) else star (actualFrameExp (v+t • u))) 0‖≤B ∧
      ‖iteratedDeriv 2 (fun t:ℝ=>if s then actualFrameExp (v+t • u) else star (actualFrameExp (v+t • u))) 0‖≤C)
    (v u:E)(hv:‖v‖≤R)(hu:‖u‖≤1)(x:Site n)(p:List Step):
    ‖deriv (fun t:ℝ=>fundamental (signedTransport (Uexp (v+t • u)) x p)) 0‖≤B*p.length ∧
    ‖iteratedDeriv 2 (fun t:ℝ=>fundamental (signedTransport (Uexp (v+t • u)) x p)) 0‖≤
      C*p.length+B^2*(p.length:ℝ)^2:=by
  have hline:ContDiff ℝ 2 (fun t:ℝ=>v+t • u):=by fun_prop
  induction p generalizing x with
  | nil=>simp [signedTransport,iteratedDeriv_const]
  | cons s p ih=>
    let f:=fun t:ℝ=>fundamental (stepUnit (Uexp (v+t • u)) x s)
    let g:=fun t:ℝ=>fundamental (signedTransport (Uexp (v+t • u)) (stepEnd x s) p)
    have hf:ContDiffAt ℝ 2 f 0:=((actualOldNativeDirectSignedStepExpOpSmooth432 x s).of_le (by simp)).comp hline |>.contDiffAt
    have hg:ContDiffAt ℝ 2 g 0:=((actualOldNativeDirectSignedWordExpOpSmooth432 (stepEnd x s) p).of_le (by simp)).comp hline |>.contDiffAt
    have hS:=actualOldNativeDirectStepLineJet432 R B C hB hC hFrame v u hv hu x s
    have hP:=ih (stepEnd x s)
    have h:=actualNativeNormProductJetCap432 hf hg (by simp [f,fund_norm_one]) (by simp [g,fund_norm_one])
      hB.le (by positivity) hC.le (by positivity) hS.1 hP.1 hS.2 hP.2
    simp only [signedTransport,fund_mul,List.length_cons,Nat.cast_add,Nat.cast_one]
    change ‖deriv (f*g) 0‖≤B*((p.length:ℝ)+1) ∧
      ‖iteratedDeriv 2 (f*g) 0‖≤C*((p.length:ℝ)+1)+B^2*((p.length:ℝ)+1)^2
    exact ⟨h.2.1.trans (by ring_nf;exact le_rfl),h.2.2.trans (by nlinarith [sq_nonneg B])⟩
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeDirectStepLineJet432
#print axioms Step17Source.Occupied.Marked.actualOldNativeDirectWordLineJet432
