import ChargeLimit.ChannelPotential

/-! The mixed differences commute without any regularity assumptions. The field and its differences are genuine linearized stencils. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Channel
open Cube
variable {i j r s μ α β : Fin 4} {c : Bool} {A B : Kernel}

lemma diff_comm (t : ℂ) (f : Covector → ℂ) (x : Covector) (i j : Fin 4) :
    diff t (fun y => diff t f y i) x j =
    diff t (fun y => diff t f y j) x i := by
  have h (u v : Covector) : x + v - u = x - u + v := by abel
  simp only [diff]
  rw [add_right_comm x (t • e j),h (t • e i) (t • e j),h (t • e j) (t • e i),
      sub_right_comm x (t • e j)]
  ring

lemma second_hessian (t : ℂ) (A : Potential) : Hessian (second t A) :=
  fun μ r s => diff_comm t (A s) 0 r μ

lemma field_alt (t : ℂ) (A : Potential) (x : Covector) : Alternates (field t A x) :=
  fun _ _ => (neg_sub _ _).symm

lemma curl_second (t : ℂ) (A : Potential) (μ r s : Fin 4) :
    curl (second t A) μ r s = diff t (fun x => field t A x r s) 0 μ := by
  simp only [curl,second,field,diff]
  ring

def measured (t : ℂ) (P Q R : Kernel) (f g : Covector → ℂ) (A : Potential) :=
  symbol P Q R (f 0) (g 0) (diff t f 0) (diff t g 0) (field t A 0) (second t A)

end ChargeLimit.Channel
