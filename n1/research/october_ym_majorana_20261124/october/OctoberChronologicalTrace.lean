-- SPDX-License-Identifier: Apache-2.0
import YM.Complex.Gaps
import Mathlib.Analysis.Complex.Schwarz

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery.Chronological
open MeasureTheory Filter Function Set Matrix YM YM.Holder
open scoped Topology BigOperators InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {ι : Type*} [DecidableEq ι] [Fintype ι] {n : ℕ}

/-- Schwarz interpolation needs clearance only at the two gaps that move.
    Every other gap may be any strictly positive integer. -/
theorem two_gap_trace {X : M ι} (h : X.PosSemidef) (b : Fin n → M ι) {N width p m : ℕ}
    (he : N=(p+p)*width) (hp : 0<p) (hw : 0<width) (hz : 0<Q X N)
    {Y Z : Fin n→ℕ} (hY : n*width+∑ s,Y s=N)
    (i j : Fin n) (hij : i≠j) (hu : Y i+m=Z i) (hv : Z j+m=Y j)
    (unchanged : ∀ s, s≠i → s≠j → Y s=Z s)
    (R : ℝ) (positive : ∀ s, 0<Y s) (roomI : R≤Y i) (roomJ : R≤Y j) (within : (m:ℝ)<R) :
    ‖(combine (fun s=>b s*X^Z s)).trace-(combine (fun s=>b s*X^Y s)).trace‖ ≤
      (2*cost X b p N)/R*m := by
  classical
  let W (z : ℂ) (s : Fin n) := (Y s:ℂ)+(if s=i then z else 0)-(if s=j then z else 0)
  let F (z : ℂ) := total h b (W z)
  have analytic : Differentiable ℂ F := by
    unfold F total
    apply (dtrace (ι:=ι)).comp (dproduct _ _)
    intro s
    exact (differentiable_const _).mul ((leap_smooth h).comp (show Differentiable ℂ (fun z=>W z s) by
      unfold W; split_ifs <;> fun_prop))
  have weight : n*rate p+(∑ s,(Y s:ℝ))/N=1 := by
    have a : (n:ℝ)*width+∑ s,(Y s:ℝ)=N := by exact_mod_cast hY
    have c : (N:ℝ)=(p+p:ℝ)*width := by exact_mod_cast he
    have hp' : (0:ℝ)<p+p := by positivity
    have wpos : 0<(width:ℝ) := by exact_mod_cast hw
    have NN : 0<(N:ℝ) := c ▸ mul_pos hp' wpos
    rw [rate,Nat.cast_add]
    field_simp
    nlinarith only [a,c,mul_pos hp' wpos]
  have Rpos : 0<R := (Nat.cast_nonneg m).trans_lt within
  have envelope (z : ℂ) (ball : ‖z‖<R) : ‖F z‖≤cost X b p N := by
    apply estimation h hp (show 0<N by rw [he]; positivity) _ _ hz
    · intro s
      obtain ⟨lo,hi⟩ := abs_le.mp (Complex.abs_re_le_norm z)
      by_cases si:s=i
      · subst s; simp [W,hij]; linarith
      by_cases sj:s=j
      · subst s; simp [W,si]; linarith
      simp [W,si,sj]
    · have conserved : (∑ s,W z s)=(∑ s,(Y s:ℂ)) := by
        simp [W,Finset.sum_add_distrib,Finset.sum_sub_distrib]
      have realConserved : (∑ s,(W z s).re)=(∑ s,(Y s:ℝ)) := by rw [← Complex.re_sum,conserved]; simp
      rwa [realConserved]
  have zero : ‖F 0‖≤cost X b p N := envelope 0 (by simpa using Rpos)
  have maps : MapsTo F (Metric.ball 0 R) (Metric.closedBall (F 0) (2*cost X b p N)) := by
    intro z member
    rw [Metric.mem_closedBall,dist_eq_norm]
    exact (norm_sub_le ..).trans (by linarith [envelope z (by simpa using member)])
  have zm : (m:ℂ)∈Metric.ball 0 R := by simpa using within
  have sch := Complex.dist_le_div_mul_dist_of_mapsTo_ball analytic.differentiableOn maps zm
  have at0 : F 0=(combine (fun s=> b s*X^Y s)).trace := by simp [F,total,W,leap_at h (positive _)]
  have target (s : Fin n) : W (m:ℂ) s=(Z s:ℂ) := by
    by_cases si:s=i
    · subst s; simp [W,hij,←hu]
    by_cases sj:s=j
    · subst s; simp [W,si,←hv]
    simp [W,si,sj,unchanged s si sj]
  have positiveZ (s : Fin n) : 0<Z s := by
    by_cases si:s=i
    · subst s; rw [←hu]; exact Nat.add_pos_left (positive _) _
    by_cases sj:s=j
    · subst s
      have hl : (m:ℝ)<Y j := within.trans_le roomJ
      have hj : m<Y j := by exact_mod_cast hl
      omega
    rw [←unchanged s si sj]
    exact positive _
  have atM : F m=(combine (fun s=>b s*X^Z s)).trace := by simp only [F,total,target,leap_at h (positiveZ _)]
  simpa [atM,at0,dist_eq_norm] using sch

/-- Replacement for the source chronological trace estimate, with its original
    bounds and integer endpoints. -/
theorem finite_lip {X : M ι} (h : X.PosSemidef) (b : Fin n → M ι) {N width p m : ℕ}
    (he : N=(p+p)*width) (hp : 0 < p) (hw : 0 < width) (hz : 0 < Q X N)
    {Y Z : Fin n → ℕ} (hY : n*width+∑ i, Y i=N)
    (i j : Fin n) (hij : i≠j) (hu : Y i+m=Z i) (hv : Z j+m=Y j)
    (hm : ∀ a : Fin n, a≠i → a≠j → Y a=Z a)
    (r : ℝ) (hr : 0<r) (hO : ∀ i : Fin n, 2*r < Y i) (hs : (m:ℝ) ≤ r) :
    ‖(combine (fun i => b i*X^Z i)).trace-(combine (fun i => b i*X^Y i)).trace‖ ≤ cost X b p N / r * m := by
  have pos (s : Fin n) : 0<Y s := by exact_mod_cast ((show 0<2*r by positivity).trans (hO s))
  have bnd := two_gap_trace h b he hp hw hz hY i j hij hu hv hm (2*r)
    pos (hO i).le (hO j).le (by linarith)
  apply bnd.trans_eq
  field_simp

end OctoberRecovery.Chronological
#print axioms OctoberRecovery.Chronological.two_gap_trace
#print axioms OctoberRecovery.Chronological.finite_lip
