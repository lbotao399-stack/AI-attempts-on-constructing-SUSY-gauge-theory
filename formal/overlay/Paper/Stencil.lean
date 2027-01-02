import Paper.Walk
import Paper.GaugeDecay
import Paper.NearProduct

/-! # The centered projection as a function of the matter links

Each gluino site has exactly one parent. After the two-link substitution
the row reads an unsigned path of length at most four. -/
namespace Paper.Center
open Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section

private lemma backward {M : ℕ+} (x : Lattice M) (i : Fin 4) : distance x (x-unitStep i) ≤ 1 := by
  rw [distance_comm]
  have h := distance_unit (x-unitStep i) i
  rw [sub_add_cancel] at h
  exact h

private lemma next {M : ℕ+} (x : Lattice M) (s : Step) : distance x (move x s) ≤ 1 := by
  unfold move
  split
  · exact distance_unit _ _
  · exact backward _ _

private lemma length {M : ℕ+} (x : Lattice M) (w : List Step) :
    distance x (arrive x w) ≤ w.length := by
  induction w generalizing x with
  | nil => exact (distance_self x).le
  | cons s w ih =>
    rw [arrive,List.length_cons]
    exact (distance_triangle x (move x s) _).trans
      ((Nat.add_le_add (next x s) (ih _)).trans (Nat.add_comm ..).le)

private lemma transport_near {M : ℕ+} (x : Lattice M) (w : List Step) {U V : GaugeField M}
    (h : AgreeNear x w.length U V) : transport U x w=transport V x w := by
  induction w generalizing x with
  | nil => rfl
  | cons s w ih =>
    rw [List.length_cons] at h
    rw [transport,transport,h x s.1 (by rw [distance_self]; omega),
      h _ s.1 ((backward x s.1).trans (by omega)),ih _ (h.mono (by have := next x s; omega))]

variable {N : ℕ+}

lemma radius (x : Lattice N) (d : Fin 4 → Fin 3) :
    distance (cellSite x 0) (cellSite x d) ≤ 4 := by
  rw [← end_site x d]
  exact (length _ _).trans (hops d)

/-- Read the same unsigned average directly on matter links. -/
def average (W : GaugeField (N*3)) : Matrix (Component N) (Component (N*3)) ℂ :=
  of fun p q =>
    let u := (sites N).symm q.1
    if u.1=p.1 ∧ p.2.1=q.2.1 then
      (1/9 : ℂ)*adjoint (transport W (cellSite p.1 0) (toCell 1 u.2)) p.2.2 q.2.2
    else 0

lemma entry (W : GaugeField (N*3)) (p : Component N) (x : Lattice N) (d : Fin 4 → Fin 3) (s i) :
    average W p (cellSite x d,s,i)=
    if x=p.1 ∧ p.2.1=s then
      (1/9 : ℂ)*adjoint (transport W (cellSite p.1 0) (toCell 1 d)) p.2.2 i
    else 0 := by
  have e : (sites N).symm (cellSite x d)=(x,d) := (sites N).symm_apply_apply (x,d)
  simp only [average,of_apply,e]

theorem average_links (U : GaugeField (N*3*2)) :
    average (fermionLinks U) = blockGluino U := by
  ext ⟨x,s,i⟩ ⟨y,t,j⟩
  obtain ⟨⟨z,d⟩,rfl⟩ := (sites N).surjective y
  change average (fermionLinks U) (x,s,i) (cellSite z d,t,j) = blockGluino U (x,s,i) (cellSite z d,t,j)
  rw [entry]
  by_cases p : z=x <;> by_cases q : s=t <;> simp [blockGluino,transport_entry,p,q,Matrix.one_apply,paths]

/-- Projection onto the lifted average, in matter units. -/
def projection (W : GaugeField (N*3)) : FieldOp (N*3) := (average W)ᵀ*average W

lemma projection_entry (W : GaugeField (N*3)) (x y : Lattice N) (d e : Fin 4 → Fin 3) (s t i j) :
    projection W (cellSite x d,s,i) (cellSite y e,t,j) =
      ∑ k, average W (x,s,k) (cellSite x d,s,i) * average W (x,s,k) (cellSite y e,t,j) := by
  rw [projection,mul_apply,Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,transpose_apply,entry]
  rw [Finset.sum_eq_single x]
  · rw [Finset.sum_eq_single s]
    · simp
    · intro u _ h
      simp [h]
    · simp
  · intro z _ h
    simp [Ne.symm h]
  · simp

private lemma bound (W : GaugeField (N*3)) (p : Component N) (q : Component (N*3)) :
    ‖average W p q‖ ≤ 1 := by
  unfold average
  rw [of_apply]
  dsimp only
  split
  · rw [norm_mul]
    have u (g : SU2) (i j) : ‖adjoint g i j‖ ≤ 1 := unitary_entry (adjointHom g) i j
    exact (mul_le_one₀ (by norm_num) (norm_nonneg _) (u _ _ _))
  · simp

lemma stencil (W : GaugeField (N*3)) (p q : Component (N*3)) :
    ‖projection W p q‖ ≤ 3 ∧ (8 < distance p.1 q.1 → projection W p q=0) ∧
      ∀ V, AgreeNear p.1 8 W V → projection W p q=projection V p q := by
  obtain ⟨l,s,i⟩ := p
  obtain ⟨m,t,j⟩ := q
  obtain ⟨⟨x,d⟩,rfl⟩ := (sites N).surjective l
  obtain ⟨⟨y,e⟩,rfl⟩ := (sites N).surjective m
  change ‖projection W (cellSite x d,s,i) (cellSite y e,t,j)‖ ≤ 3 ∧
    (8 < distance (cellSite x d) (cellSite y e) → projection W (cellSite x d,s,i) (cellSite y e,t,j)=0) ∧
    ∀ V, AgreeNear (cellSite x d) 8 W V →
      projection W (cellSite x d,s,i) (cellSite y e,t,j)=projection V (cellSite x d,s,i) (cellSite y e,t,j)
  rw [projection_entry]
  refine ⟨?_,?_,?_⟩
  · refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g:=fun _ => (1:ℝ)) fun k _ => ?_).trans ?_)
    · rw [norm_mul]
      exact mul_le_one₀ (bound _ _ _) (norm_nonneg _) (bound _ _ _)
    · norm_num
  · intro h
    have n : y ≠ x := by
      intro z
      subst y
      have t := distance_triangle (cellSite x d) (cellSite x 0) (cellSite x e)
      rw [distance_comm (cellSite x d) (cellSite x 0)] at t
      have := radius x d
      have := radius x e
      omega
    simp [entry,n]
  · intro V h
    have r (f) : transport W (cellSite x 0) (toCell 1 f)=transport V (cellSite x 0) (toCell 1 f) := by
      apply transport_near
      apply h.mono
      rw [distance_comm]
      exact (Nat.add_le_add (radius x d) (hops f)).trans (by norm_num)
    rw [projection_entry]
    simp only [entry,r]

end
end Paper.Center
