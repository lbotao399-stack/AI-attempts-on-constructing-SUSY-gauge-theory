import ActualCanonicalMassRead
import ActualChargedSelectedRoot
/-! Exact compression of the measured mass trace. Candidate native algebra. -/
set_option autoImplicit false
noncomputable section
namespace YM.CF.Tap.Charged
open Matrix
variable {n:Type*}[Fintype n][DecidableEq n]
lemma compressedTrace (L R J W:Matrix n n ℂ)
    (hL:L*L=L)(hR:R*R=R)(sL:Lᴴ=L)(sR:Rᴴ=R):
    trace ((L*J*R)ᴴ*(L*W*R))=trace ((L*J*R)ᴴ*W):=by
  simp only [Matrix.conjTranspose_mul,sL,sR]
  calc
    trace (R*(Jᴴ*L)*(L*W*R))=trace ((R*Jᴴ*L*L)*W*R):=by simp only [Matrix.mul_assoc]
    _=trace (R*Jᴴ*L*W*R):=by rw [show R*Jᴴ*L*L=R*Jᴴ*L from by rw [Matrix.mul_assoc (R*Jᴴ),hL]]
    _=trace (R*(R*Jᴴ*L*W)):=trace_mul_comm _ _
    _=trace (R*Jᴴ*L*W):=by rw [←Matrix.mul_assoc,←Matrix.mul_assoc,←Matrix.mul_assoc,hR]
    _=trace (R*(Jᴴ*L)*W):=by simp only [Matrix.mul_assoc]
end YM.CF.Tap.Charged
