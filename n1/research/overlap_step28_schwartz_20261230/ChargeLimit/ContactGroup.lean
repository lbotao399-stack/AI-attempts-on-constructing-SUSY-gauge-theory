import ChargeLimit.ContactChange

/-! Additivity of the contraction parameter supplies the inverse. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Contact
variable {N : ℕ+}
open ChargeLimit.Finite

def wick (N : ℕ+) (t : ℂ) := (exists_map N t).choose
theorem rule (N : ℕ+) (t : ℂ) : Rule t (wick N t) := (exists_map N t).choose_spec

theorem wick_zero (A : Grassmann N) : wick N 0 A = A :=
  LinearMap.congr_fun ((rule N 0).unique (identity N)) A

theorem wick_one (N : ℕ+) : wick N 1 = average N :=
  (rule N 1).unique (average_rule N)

theorem wick_unit (N : ℕ+) (t : ℂ) : wick N t 1 = 1 := (rule N t).unit

theorem wick_insert (t : ℂ) (p : Component N) (A : Grassmann N) :
    wick N t (A * gluino p) = wick N t A * gluino p +
      ∑ r, (t * C N p r) • wick N t (Paper.deriv r A) := (rule N t).insert p A

theorem wick_deriv (t : ℂ) (p : Component N) (A : Grassmann N) :
    Paper.deriv p (wick N t A) = wick N t (Paper.deriv p A) := (rule N t).derivative p A

theorem wick_add (s t : ℂ) (A : Grassmann N) :
    wick N s (wick N t A) = wick N (s+t) A :=
  LinearMap.congr_fun (((rule N s).comp (rule N t)).unique (rule N _)) A

theorem wick_left (t : ℂ) (A : Grassmann N) : wick N (-t) (wick N t A) = A := by
  rw [wick_add,neg_add_cancel,wick_zero]

theorem wick_right (t : ℂ) (A : Grassmann N) : wick N t (wick N (-t) A) = A := by
  rw [wick_add,add_neg_cancel,wick_zero]

def transport (N : ℕ+) (t : ℂ) : Grassmann N ≃ₗ[ℂ] Grassmann N :=
  LinearEquiv.ofLinear (wick N t) (wick N (-t))
    (LinearMap.ext (wick_right t)) (LinearMap.ext (wick_left t))

theorem wick_gen (t : ℂ) (p : Component N) : wick N t (gluino p) = gluino p := by
  have h := wick_insert t p 1
  simpa only [Paper.deriv_one,map_zero,wick_unit,one_mul,smul_zero,
    Finset.sum_const_zero,add_zero] using h

theorem wick_pair (t : ℂ) (p q : Component N) :
    wick N t (gluino p * gluino q) = gluino p * gluino q + (t * C N q p) • 1 := by
  have e (r : Component N) :
      Paper.deriv r (gluino p) = if r = p then 1 else 0 := by
    change Paper.deriv r (gen p) = _
    simpa only [one_mul,Paper.deriv_one,zero_mul,sub_zero] using
      (deriv_gen r p (1 : Grassmann N))
  rw [wick_insert,wick_gen,Finset.sum_eq_single p]
  · rw [e,if_pos rfl,wick_unit]
  · intro r _ hr
    rw [e,if_neg hr,map_zero,smul_zero]
  exact fun hn => absurd (Finset.mem_univ p) hn

end ChargeLimit.Contact
