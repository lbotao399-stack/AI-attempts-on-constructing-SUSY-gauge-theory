import TargetScheduleSuffix.BackRead

/-! Order, continuity and the parameter displacement of the second reading. -/

namespace TargetScheduleSuffix
open Paper.Step13TraceCore Paper.Step13ScalarAssembly Paper.Step13DependentLocalReturn
open Paper.Step13DependentLocalFit Paper.Step14DependentHolomorphicFit
open Set Filter
open scoped Topology
noncomputable section
attribute [local instance] History.ng History.space History.conj
variable {n K : ℕ} (A : History n) (B : History (K+n))

theorem real_domain {x l h : ℝ} (hl : 0 ≤ l) (hh : h ≤ A.r 0 / 8)
    (hx : x ∈ Icc l h) : domain A x := by
  rw [domain,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hl.trans hx.1)]
  exact hx.2.trans hh

theorem shift_secant {s t : ℝ} (hs : domain B s) (ht : domain B t) (le : s ≤ t) :
    398 / 399 * (t - s) ≤ changeAt A B t - changeAt A B s ∧
    changeAt A B t - changeAt A B s ≤ 400 / 399 * (t - s) := by
  simp only [changeAt,sub_sub_sub_cancel_right]
  exact secant B hs ht le _

theorem shift_order {l h : ℝ} (hl : 0 ≤ l) (hb : h ≤ B.r 0 / 8) :
    StrictMonoOn (changeAt A B) (Icc l h) ∧ ContinuousOn (changeAt A B) (Icc l h) := by
  have rate (s) (hs : s ∈ Icc l h) (t) (ht : t ∈ Icc l h) (le : s ≤ t) :=
    shift_secant A B (real_domain B hl hb hs) (real_domain B hl hb ht) le
  constructor
  · intro s hs t ht lt
    linarith [(rate s hs t ht lt.le).1]
  · apply LipschitzOnWith.continuousOn (K := ⟨400/399,by norm_num⟩)
    apply LipschitzOnWith.of_dist_le_mul
    intro s hs t ht
    rw [Real.dist_eq,Real.dist_eq]
    change _ ≤ (400:ℝ) / 399 * _
    apply abs_le.mpr
    rcases le_total s t with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      obtain ⟨a,b⟩ := rate s hs t ht h
      constructor <;> linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      obtain ⟨a,b⟩ := rate t ht s hs h
      constructor <;> linarith

def drift : ℝ := (center B (up K (0 : Fin (n+1)))).re - A.x
def toll : ℝ := cost B (up K (0 : Fin (n+1)))

theorem exact_bounds {t : ℝ} (ht : domain B t) :
    drift A B - toll (n:=n) (K:=K) B ≤ changeAt A B t - t ∧
    changeAt A B t - t ≤ drift A B + toll (n:=n) (K:=K) B := by
  have h := real_error B ht (up K (0 : Fin (n+1)))
  simp only [changeAt,drift,toll]
  constructor <;> linarith [abs_le.mp h]

end
end TargetScheduleSuffix

#print axioms TargetScheduleSuffix.real_domain
#print axioms TargetScheduleSuffix.shift_secant
#print axioms TargetScheduleSuffix.shift_order
#print axioms TargetScheduleSuffix.drift
#print axioms TargetScheduleSuffix.toll
#print axioms TargetScheduleSuffix.exact_bounds
