import Paper.GluinoForm

/-! # Decay and dependence on distant links under multiplication

The radius in the second estimate is measured from the row site.
For a product, sites near the column can still be far from the row.
A square root of the rate pays for the intervening sum. -/
namespace Paper
open Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {N : ℕ+} {S : Set (GaugeField N)}
variable {A B : GaugeField N → FieldOp N} {a b r : ℝ}

/-- The two entry bounds required by controlled_of_gap. -/
structure Localized (S : Set (GaugeField N)) (A : GaugeField N → FieldOp N) (a r : ℝ) : Prop where
  entries : ∀ U ∈ S, ∀ p q, ‖A U p q‖ ≤ a*r^distance p.1 q.1
  change : ∀ U ∈ S, ∀ V ∈ S, ∀ p q R, AgreeNear p.1 R U V → ‖A U p q-A V p q‖ ≤ a*r^R

namespace Localized

lemma add (f : Localized S A a r) (g : Localized S B b r) :
    Localized S (fun U => A U + B U) (a+b) r := by
  constructor
  · intro U hu p q
    rw [Matrix.add_apply,add_mul]
    exact (norm_add_le _ _).trans (add_le_add (f.entries U hu p q) (g.entries U hu p q))
  · intro U hu V hv p q R h
    rw [Matrix.add_apply,Matrix.add_apply,add_sub_add_comm,add_mul]
    exact (norm_add_le _ _).trans (add_le_add (f.change U hu V hv p q R h) (g.change U hu V hv p q R h))

lemma slower {s : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) (le : r ≤ s) (f : Localized S A a r) :
    Localized S A a s := by
  have u (d : ℕ) : a*r^d ≤ a*s^d := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr le d) ha
  exact ⟨fun U h p q => (f.entries U h p q).trans (u _),
    fun U h V k p q R e => (f.change U h V k p q R e).trans (u _)⟩

/-- A common summability constant for rows and columns at all periods. -/
lemma weight (h : 0 < r) (l : r < 1) :
    ∃ M : ℝ, 0 < M ∧ ∀ (N : ℕ+) (x : Lattice N),
      ∑ p : Component N, r^distance x p.1 ≤ M := by
  obtain ⟨M,p,s⟩ := lattice_sum h l
  refine ⟨12*M,by positivity,fun N x => ?_⟩
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,
    ← Finset.mul_sum]
  norm_num
  linarith [s N x]

private lemma one_le {s : ℝ} (hs : 0 < s) (h : s < 1) (k : ℕ) : s^k ≤ 1 :=
  pow_le_one₀ hs.le h.le

/-- Variation of the second factor, multiplied by the decay of the first.
There is no agreement hypothesis on V beyond the stated ball. -/
private lemma shift {s : ℝ} (hs : 0 < s) (h : s < 1) (e : s^2=r)
    (hb : 0 ≤ b) (g : Localized S B b r) (U : GaugeField N) (hu : U ∈ S)
    (V : GaugeField N) (hv : V ∈ S) (p : Lattice N) (k q : Component N) (R : ℕ)
    (near : AgreeNear p R U V) :
    s^distance p k.1 * ‖B U k q-B V k q‖ ≤ 2*b*s^R := by
  by_cases d : distance p k.1 ≤ R
  · have n := g.change U hu V hv k q (R-distance p k.1) (near.mono (by omega))
    rw [← e,← pow_mul] at n
    refine (mul_le_mul_of_nonneg_left n (by positivity)).trans ?_
    rw [mul_left_comm,← pow_add]
    have p1 := pow_le_pow_of_le_one hs.le h.le
      (show R ≤ distance p k.1 + 2*(R-distance p k.1) by omega)
    exact (mul_le_mul_of_nonneg_left p1 hb).trans (by nlinarith [show 0 ≤ b*s^R by positivity])
  · have z (W) (hw : W ∈ S) : ‖B W k q‖ ≤ b := by
      have n := g.entries W hw k q
      rw [← e,← pow_mul] at n
      exact n.trans (mul_le_of_le_one_right hb (one_le hs h _))
    rw [mul_comm]
    exact mul_le_mul ((norm_sub_le _ _).trans (by linarith [z U hu,z V hv]))
      (pow_le_pow_of_le_one hs.le h.le (by omega)) (by positivity) (by positivity)

lemma mul {s M : ℝ} (hs : 0 < s) (h : s < 1) (e : s^2=r)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (sum : ∀ x : Lattice N, ∑ p : Component N, s^distance x p.1 ≤ M)
    (f : Localized S A a r) (g : Localized S B b r) :
    Localized S (fun U => A U * B U) (3*a*b*M) s := by
  have nn : 0 ≤ r := e ▸ sq_nonneg s
  have ss : r ≤ s := e ▸ (by nlinarith : s^2 ≤ s)
  have row (x : Lattice N) : (∑ k : Component N, s^distance k.1 x) ≤ M := by
    simpa only [distance_comm _ x] using sum x
  have nM (x : Lattice N) : 0 ≤ M :=
    (Finset.sum_nonneg (fun k _ => pow_nonneg hs.le (distance x (k : Component N).1))).trans (sum x)
  constructor
  · intro U hu p q
    have step (k : Component N) :
        ‖A U p k * B U k q‖ ≤ (a*b*s^distance p.1 q.1)*s^distance p.1 k.1 := by
      rw [norm_mul]
      refine (mul_le_mul (f.entries U hu p k) ((g.slower hb nn ss).entries U hu k q)
        (norm_nonneg _) (by positivity)).trans ?_
      rw [← e,← pow_mul]
      calc
        _ = a*b*s^(2*distance p.1 k.1+distance k.1 q.1) := by rw [pow_add]; ring
        _ ≤ a*b*s^(distance p.1 q.1+distance p.1 k.1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hs.le h.le
            (by have := distance_triangle p.1 k.1 q.1; omega)) (by positivity)
        _ = _ := by rw [pow_add]; ring
    rw [Matrix.mul_apply]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun k _ => step k)).trans ?_)
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (sum p.1) (by positivity)).trans ?_
    have := nM p.1
    nlinarith [show 0 ≤ a*b*M*s^distance p.1 q.1 by positivity]
  · intro U hu V hv p q R near
    have step (k : Component N) :
        ‖A U p k*B U k q-A V p k*B V k q‖ ≤
          a*b*s^R*s^distance k.1 q.1 + 2*a*b*s^R*s^distance p.1 k.1 := by
      rw [show A U p k*B U k q-A V p k*B V k q =
        (A U p k-A V p k)*B U k q + A V p k*(B U k q-B V k q) by ring]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul]
        refine (mul_le_mul ((f.slower ha nn ss).change U hu V hv p k R near)
          ((g.slower hb nn ss).entries U hu k q) (norm_nonneg _) (by positivity)).trans ?_
        exact le_of_eq (by ring)
      · rw [norm_mul]
        refine (mul_le_mul_of_nonneg_right (f.entries V hv p k) (norm_nonneg _)).trans ?_
        rw [← e,← pow_mul,two_mul,pow_add]
        have t := mul_le_mul_of_nonneg_left (shift hs h e hb g U hu V hv p.1 k q R near)
          (show 0 ≤ a*s^distance p.1 k.1 by positivity)
        convert t using 1 <;> ring
    rw [Matrix.mul_apply,Matrix.mul_apply,← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun k _ => step k)).trans ?_)
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
    refine (add_le_add (mul_le_mul_of_nonneg_left (row q.1) (by positivity))
      (mul_le_mul_of_nonneg_left (sum p.1) (by positivity))).trans ?_
    exact le_of_eq (by ring)

end Localized
end
end Paper
