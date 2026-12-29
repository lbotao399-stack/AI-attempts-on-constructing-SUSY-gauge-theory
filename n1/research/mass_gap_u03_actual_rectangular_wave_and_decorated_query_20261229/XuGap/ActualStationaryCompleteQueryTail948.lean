import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith

/-! Original Components (2) complete joined query support
has old cover n, incoming slots d and attached true kernel
length D. An unmatched short chart can only consume one
of the three already reserved exponential prices. -/
noncomputable section
namespace XuGap.ActualStationaryCompleteQueryTail948

theorem actual_query_rate (L b a k n d D N C:ℝ)
    (hL:1≤L) (hb:1≤b) (hk:0≤k)
    (hk0:k≤1/2) (hk1:k≤Real.log 2) (hk2:k≤a)
    (hn:0≤n) (hd:0≤d) (hD:0≤D)
    (hC:0<C) (hN:2*C*b≤N)
    (hfail:N≤C*b*(1+n/L+d)+C*D):
    k*(N/(2*C*b))≤n/2+Real.log 2*d+a*D:=by
  have hLp:0<L:=by linarith
  have hbp:0<b:=by linarith
  have hCb:0<C*b:=mul_pos hC hbp
  have hnL:n/L≤n :=(div_le_iff₀ hLp).mpr (by nlinarith)
  have hDb:D/b≤D :=(div_le_iff₀ hbp).mpr (by nlinarith)
  have heq:C*b*(n/L+d+D/b)=C*b*(n/L+d)+C*D:=by field_simp;ring
  have hgap:N/2≤C*b*(n/L+d+D/b):=by rw [heq];nlinarith
  have ht:N/(2*C*b)≤n/L+d+D/b:=by
    apply (div_le_iff₀ (by positivity : 0<2*C*b)).mpr
    nlinarith [hgap]
  have h1:k*(n/L)≤n/2:=(mul_le_mul_of_nonneg_left hnL hk).trans (by nlinarith [mul_le_mul_of_nonneg_right hk0 hn])
  have h2:k*d≤Real.log 2*d:=mul_le_mul_of_nonneg_right hk1 hd
  have h3:k*(D/b)≤a*D:=(mul_le_mul_of_nonneg_left hDb hk).trans (mul_le_mul_of_nonneg_right hk2 hD)
  calc
    _≤k*(n/L+d+D/b):=mul_le_mul_of_nonneg_left ht hk
    _≤_:=by linarith

variable {Γ:Type*}
theorem full_query_tail (rate:Γ→ℝ) (m:Γ→ℝ)
    (bad:Γ→Prop) [DecidablePred bad]
    (s B:ℝ) (hm:∀γ,0≤m γ)
    (hs:Summable (fun γ=>Real.exp (rate γ)*m γ))
    (hB:(∑' γ,Real.exp (rate γ)*m γ)≤B)
    (hbad:∀γ,bad γ→s≤rate γ):
    Summable (fun γ=>if bad γ then m γ else 0) ∧
      (∑' γ,if bad γ then m γ else 0)≤Real.exp (-s)*B:=by
  have hdom(γ:Γ):(if bad γ then m γ else 0)≤Real.exp (-s)*(Real.exp (rate γ)*m γ):=by
    by_cases hb:bad γ
    · rw [if_pos hb,←mul_assoc,←Real.exp_add]
      have h:1≤Real.exp (-s+rate γ):=Real.one_le_exp_iff.mpr (by linarith [hbad γ hb])
      simpa only [one_mul] using mul_le_mul_of_nonneg_right h (hm γ)
    · rw [if_neg hb]
      exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le (hm γ))
  have hsum:Summable (fun γ=>if bad γ then m γ else 0):=
    Summable.of_nonneg_of_le (fun γ=>by split <;> simp [hm]) hdom (hs.mul_left _)
  refine ⟨hsum,?_⟩
  calc
    _≤∑' γ,Real.exp (-s)*(Real.exp (rate γ)*m γ):=hsum.tsum_le_tsum hdom (hs.mul_left _)
    _=Real.exp (-s)*(∑' γ,Real.exp (rate γ)*m γ):=tsum_mul_left
    _≤_:=mul_le_mul_of_nonneg_left hB (Real.exp_pos _).le

end XuGap.ActualStationaryCompleteQueryTail948
end
#print axioms XuGap.ActualStationaryCompleteQueryTail948.actual_query_rate
#print axioms XuGap.ActualStationaryCompleteQueryTail948.full_query_tail
