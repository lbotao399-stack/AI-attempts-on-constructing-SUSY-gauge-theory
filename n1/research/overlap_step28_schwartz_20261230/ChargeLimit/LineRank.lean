import ChargeLimit.Binary

/-! Restrict *zeros* to one projective direction. All three equation
types can then be tested by linear equations in (|r|²,t), even though
their numerical values are not all linear in these two variables. -/
noncomputable section
namespace ChargeLimit.Monomials

variable {ι : Type*} {P : ι → PlaneFunction}

def coord {n : ℕ} (i : Fin n) (z : ℂ) : (Fin n → ℂ) →ₗ[ℂ] ℂ := z • LinearMap.proj i

lemma Plane.on_line {F : PlaneFunction} (h : Plane F) (u v : ℂ) :
    ∃ L : (Fin 2 → ℂ) →ₗ[ℂ] ℂ, ∀ r t,
      F (r*u) (r*v) t = 0 ↔ L ![r*star r,t] = 0 := by
  cases h with
  | first a b =>
    let d := u*a+v*b
    refine ⟨coord 0 d,fun r t => ?_⟩
    change r*u*a+r*v*b = 0 ↔ d*(r*star r) = 0
    rw [show r*u*a+r*v*b = r*d by unfold d; ring]
    simp [mul_eq_zero,or_comm]
  | second a b c =>
    let d := u*u*a+u*v*b+v*v*c
    refine ⟨coord 0 d,fun r t => ?_⟩
    change r*u*(r*u)*a+r*u*(r*v)*b+r*v*(r*v)*c = 0 ↔ d*(r*star r) = 0
    rw [show r*u*(r*u)*a+r*u*(r*v)*b+r*v*(r*v)*c = r*r*d by unfold d; ring]
    simp [mul_eq_zero,or_comm]
  | mixed a b c d e =>
    let D := u*star u*a+u*star v*b+v*star u*c+v*star v*d
    refine ⟨coord 0 D - coord 1 e,fun r t => ?_⟩
    change r*u*star (r*u)*a + r*u*star (r*v)*b + r*v*star (r*u)*c +
      r*v*star (r*v)*d - t*e = 0 ↔ D*(r*star r)-e*t = 0
    apply iff_of_eq
    congr 1
    unfold D
    rw [star_mul',star_mul']
    ring

lemma line_two (h : ∀ i, Plane (P i)) (u v : ℂ) :
    ∃ s : Finset ι, s.card ≤ 2 ∧ ∀ z y t, Line u v z y →
      (∀ i ∈ s, P i z y t = 0) → ∀ i, P i z y t = 0 := by
  choose L hL using fun i => (h i).on_line u v
  obtain ⟨s,hs,he⟩ := finite_equations fun i => LinearMap.ker (L i)
  refine ⟨s,by simpa [Module.finrank_pi] using hs,?_⟩
  rintro _ _ t ⟨r,rfl,rfl⟩
  simp only [hL]
  exact (he ![r*star r,t]).mp

lemma Sesqui.lift {F : PlaneFunction} (h : Sesqui F) :
    ∃ L : (Fin 5 → ℂ) →ₗ[ℂ] ℂ, ∀ z y t,
      F z y t = L ![z*star z,z*star y,y*star z,y*star y,t] := by
  obtain ⟨a,b,c,d,e,h⟩ := h
  refine ⟨coord 0 a + coord 1 b + coord 2 c + coord 3 d - coord 4 e,fun z y t => ?_⟩
  rw [h]
  change _ = a*(z*star z)+b*(z*star y)+c*(y*star z)+d*(y*star y)-e*t
  ring

theorem plane_five (h : ∀ i, Plane (P i)) :
    ∃ s : Finset ι, s.card ≤ 5 ∧ ∀ z y t, (∀ i ∈ s, P i z y t = 0) →
      ∀ i, P i z y t = 0 := by
  classical
  by_cases hs : ∀ i, Sesqui (P i)
  · choose L hL using fun i => (hs i).lift
    obtain ⟨s,hc,he⟩ := finite_equations fun i => LinearMap.ker (L i)
    refine ⟨s,by simpa [Module.finrank_pi] using hc,fun z y t => ?_⟩
    simp only [hL]
    exact (he _).mp
  push Not at hs
  obtain ⟨i,hi⟩ := hs
  obtain ⟨a,b,c,d,he⟩ := (h i).cover hi
  obtain ⟨s,hs,es⟩ := line_two h a b
  obtain ⟨r,hr,er⟩ := line_two h c d
  refine ⟨insert i (s ∪ r),?_,fun z y t hf => ?_⟩
  · exact (Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ ((Finset.card_union_le _ _).trans (Nat.add_le_add hs hr)))
  rcases he z y t (hf i (Finset.mem_insert_self ..)) with h₁|h₂
  · exact es z y t h₁ fun j hj => hf j
      (Finset.mem_insert_of_mem (Finset.mem_union_left _ hj))
  · exact er z y t h₂ fun j hj => hf j
      (Finset.mem_insert_of_mem (Finset.mem_union_right _ hj))

end ChargeLimit.Monomials
