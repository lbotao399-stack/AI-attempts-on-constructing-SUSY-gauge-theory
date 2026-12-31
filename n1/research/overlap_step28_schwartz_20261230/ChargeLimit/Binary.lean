import ChargeLimit.FiniteRank
import Mathlib.Tactic.FieldSimp

/-! Over the two complex current coefficients, every nonzero
homogeneous linear or quadratic equation cuts out at most two
projective points. The zero vector lies on both lines. -/
noncomputable section
namespace ChargeLimit.Monomials

abbrev PlaneFunction := ℂ → ℂ → ℂ → ℂ

inductive Plane : PlaneFunction → Prop
  | first (a b : ℂ) : Plane (fun z y _ => z*a + y*b)
  | second (a b c : ℂ) : Plane (fun z y _ => z*z*a + z*y*b + y*y*c)
  | mixed (a b c d e : ℂ) : Plane (fun z y t =>
      z*star z*a + z*star y*b + y*star z*c + y*star y*d - t*e)

def Sesqui (P : PlaneFunction) : Prop :=
  ∃ a b c d e : ℂ, ∀ z y t, P z y t =
    z*star z*a + z*star y*b + y*star z*c + y*star y*d - t*e

def Line (a b z y : ℂ) : Prop := ∃ r : ℂ, z = r * a ∧ y = r * b

def Covered (P : PlaneFunction) : Prop :=
  ∃ a b c d, ∀ z y t, P z y t = 0 → Line a b z y ∨ Line c d z y

lemma axis {z y : ℂ} (h : z = 0) : Line 0 1 z y := ⟨y,by simp [h],by simp⟩

lemma linear_line (a b : ℂ) (h : ¬(a = 0 ∧ b = 0)) :
    ∃ c d, ∀ z y, z*a + y*b = 0 → Line c d z y := by
  by_cases hb : b = 0
  · refine ⟨0,1,fun z y he => axis ?_⟩
    simpa [hb,show a ≠ 0 from fun ha => h ⟨ha,hb⟩] using he
  refine ⟨1,-a/b,fun z y he => ⟨z,(mul_one z).symm,?_⟩⟩
  rw [← mul_div_assoc,eq_div_iff hb,mul_neg]
  exact eq_neg_of_add_eq_zero_left (by rwa [add_comm])

lemma two_lines (a b c : ℂ) (h : ¬(a = 0 ∧ b = 0 ∧ c = 0)) :
    Covered (fun z y _ => z*z*a + z*y*b + y*y*c) := by
  by_cases hc : c = 0
  · obtain ⟨u,v,hu⟩ := linear_line a b (fun he => h ⟨he.1,he.2,hc⟩)
    refine ⟨0,1,u,v,?_⟩
    intro z y _ he
    have hz : z * (z*a + y*b) = 0 := by
      simpa only [hc,mul_zero,add_zero,mul_add,← mul_assoc] using he
    exact (mul_eq_zero.mp hz).imp axis (hu z y)
  by_cases hr : ∃ r : ℂ, a + r*b + r*r*c = 0
  · obtain ⟨r,hr⟩ := hr
    obtain ⟨u,v,hu⟩ := linear_line (b+r*c) c (fun he => hc he.2)
    refine ⟨1,r,u,v,?_⟩
    intro z y _ he
    change z*z*a + z*y*b + y*y*c = 0 at he
    have hz : (y-z*r) * (z*(b+r*c) + y*c) = 0 := calc
      _ = z*z*a + z*y*b + y*y*c - z*z*(a + r*b + r*r*c) := by ring
      _ = 0 := by rw [he,hr,mul_zero,sub_zero]
    rcases mul_eq_zero.mp hz with h₁|h₂
    · exact Or.inl ⟨z,(mul_one z).symm,sub_eq_zero.mp h₁⟩
    · exact Or.inr (hu z y h₂)
  refine ⟨0,1,0,1,?_⟩
  intro z y _ he
  left
  apply axis
  by_contra hz
  apply hr
  refine ⟨y/z,?_⟩
  apply (mul_eq_zero.mp (show z*z*(a + y/z*b + y/z*(y/z)*c) = 0 from ?_)).resolve_left
    (mul_ne_zero hz hz)
  convert he using 1
  field_simp

lemma Plane.cover {P : PlaneFunction} (h : Plane P) (hs : ¬ Sesqui P) : Covered P := by
  cases h with
  | mixed a b c d e => exact (hs ⟨a,b,c,d,e,fun _ _ _ => rfl⟩).elim
  | first a b =>
    have hn : ¬(a = 0 ∧ b = 0) := by
      rintro ⟨rfl,rfl⟩
      exact hs ⟨0,0,0,0,0,by simp⟩
    obtain ⟨u,v,hu⟩ := linear_line a b hn
    exact ⟨u,v,u,v,fun z y _ he => Or.inl (hu z y he)⟩
  | second a b c =>
    apply two_lines
    rintro ⟨rfl,rfl,rfl⟩
    exact hs ⟨0,0,0,0,0,by simp⟩

lemma Shape.restrict {P : ℂ → ℂ → ℂ → ℂ → ℂ} (h : Shape P) (u v : ℂ) :
    Plane fun z y t => P z y (z*u + y*v) t := by
  cases h with
  | first a b c =>
    have he : (fun z y (_ : ℂ) => z*a+y*b-(z*u+y*v)*c) =
        (fun z y (_ : ℂ) => z*(a-u*c)+y*(b-v*c)) := by funext z y t; ring
    rw [he]
    exact .first _ _
  | second => exact .second _ _ _
  | mixed => exact .mixed _ _ _ _ _

end ChargeLimit.Monomials
