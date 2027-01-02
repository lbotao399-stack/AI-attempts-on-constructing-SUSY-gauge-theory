import BroadPair

/-! # The compact reflection region avoids all spatial-temporal collisions -/
namespace Paper.Reflection
open Filter
open scoped Topology SchwartzMap
noncomputable section
variable {k r : ℕ} {f : 𝓢(Fin k → Space,ℂ)} {g : 𝓢(Fin r → Space,ℂ)}

theorem broadRegion_separated
    (hf : ∀ y ∈ tsupport f, Function.Injective y)
    (hg : ∀ y ∈ tsupport g, Function.Injective y)
    (hp : ∀ y ∈ tsupport f, ∀ j, 0 < y j 3)
    (hq : ∀ y ∈ tsupport g, ∀ j, 0 < y j 3)
    {η : ℝ} {y : Fin (r+k) → Space} (hy : y ∈ broadRegion f g η) :
    Function.Injective y := by
  obtain ⟨⟨a,u,v⟩,⟨⟨ha,_⟩,hu,hv⟩,rfl⟩ := hy
  change Function.Injective (joinedPositions a (u,v))
  have hcross (i : Fin r) (j : Fin k) : v i ≠ mirrorPosition a (u j) := by
    intro h
    have he : v i 3 = -a - u j 3 := congrArg (fun x : Space => x 3) h
    linarith only [he,ha,hp u hu j,hq v hv i]
  intro i j
  induction i using Fin.addCases with
  | left i =>
    induction j using Fin.addCases with
    | left j =>
      simp only [joinedPositions,Fin.append_left]
      intro h
      exact congrArg _ (hg v hv h)
    | right j =>
      simp only [joinedPositions,Fin.append_left,Fin.append_right]
      exact fun h => (hcross i (Fin.rev j) h).elim
  | right i =>
    induction j using Fin.addCases with
    | left j =>
      simp only [joinedPositions,Fin.append_left,Fin.append_right]
      exact fun h => (hcross j (Fin.rev i) h.symm).elim
    | right j =>
      simp only [joinedPositions,Fin.append_right]
      intro h
      have he := congrArg (mirrorPosition a) h
      rw [mirrorPosition_twice,mirrorPosition_twice] at he
      have hr := congrArg Fin.rev (hf u hu he)
      rw [Fin.rev_rev,Fin.rev_rev] at hr
      rw [hr]

theorem broadRegion_time {R η : ℝ}
    (hp : ∀ y ∈ tsupport f, ∀ j, 0 < y j 3 ∧ y j 3 ≤ R)
    (hq : ∀ y ∈ tsupport g, ∀ j, 0 < y j 3 ∧ y j 3 ≤ R)
    {y : Fin (r+k) → Space} (hy : y ∈ broadRegion f g η) :
    ∀ i, |y i 3| ≤ R+η := by
  obtain ⟨⟨a,u,v⟩,⟨⟨ha,ha'⟩,hu,hv⟩,rfl⟩ := hy
  intro i
  change |joinedPositions a (u,v) i 3| ≤ R+η
  induction i using Fin.addCases with
  | left i =>
    simp only [joinedPositions,Fin.append_left]
    rw [abs_of_pos (hq v hv i).1]
    linarith only [ha,ha',(hq v hv i).2]
  | right j =>
    simp only [joinedPositions,Fin.append_right]
    change |-a-u (Fin.rev j) 3| ≤ R+η
    rw [abs_of_neg (by linarith only [ha,(hp u hu (Fin.rev j)).1] :
      -a - u (Fin.rev j) 3 < 0)]
    linarith only [ha',(hp u hu (Fin.rev j)).2]

end
end Paper.Reflection
