import Paper.FlatMode
import Paper.Marked

/-! # A fine plaquette can fluctuate at fixed gluino transports

The second side of a square based at an odd site is on no retained
path. Its starting point is even in the first direction, while the
edge points in the second direction. At a flat lift this one change
turns every affected plaquette by the same distance. -/

namespace Paper.FlatMode
open Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {N : ℕ+}

/-- The two kinds of midpoints are disjoint even for a one-site retained grid. -/
lemma disjoint (x y : Lattice N) {i j : Fin 4} (h : i≠j) :
    fineSite x + unitStep i ≠ fineSite y + unitStep j := by
  intro e
  have k := congrFun e i
  simp only [Pi.add_apply,step_other h.symm,add_zero,step_self,fineSite] at k
  have c := congrArg (ZMod.castHom (show 2 ∣ (N*2 : ℕ+).val from
    ⟨N.val,by simp [mul_comm]⟩) (ZMod 2)) k
  simp only [map_add,map_one,map_natCast] at c
  push_cast at c
  rw [show (2:ZMod 2)=0 from rfl,zero_mul,zero_mul] at c
  exact absurd c (by decide)

def disturb {M : ℕ+} (U : GaugeField M) (e : Lattice M × Fin 4) (g : SU2) :
    GaugeField M := Function.update U e (g*U e)

theorem unchanged (U : GaugeField (N*2)) (x : Lattice N) {i j : Fin 4} (h : i≠j) (g : SU2) :
    fermionLinks (disturb U (fineSite x+unitStep i,j) g) = fermionLinks U := by
  funext ⟨y,k⟩
  have n₁ : (fineSite y,k) ≠ (fineSite x+unitStep i,j) :=
    fun p => site_odd y x i (congrArg Prod.fst p.symm)
  have n₂ : (fineSite y+unitStep k,k) ≠ (fineSite x+unitStep i,j) := by
    intro p
    have q := congrArg Prod.snd p
    change k=j at q
    subst k
    exact disjoint x y h (congrArg Prod.fst p.symm)
  simp only [fermionLinks,disturb,Function.update_of_ne n₁,Function.update_of_ne n₂]

variable {U : GaugeField (N*2)} (flatU : ∀ y k l, plaquette U y k l = 1)
include flatU

private lemma move (y : Lattice (N*2)) {k l : Fin 4} (h : k≠l)
    (z : Lattice (N*2)) (g : SU2) :
    size (plaquette (disturb U (z,l) g) y k l) =
      if y+unitStep k=z ∨ y=z then size g else 0 := by
  have p := flatU y k l
  have n : y+unitStep k≠y := by
    intro e
    haveI : Fact (1 < (N*2 : ℕ+).val) := ⟨by simp; have := N.pos; omega⟩
    have q := congrFun e k
    simp only [Pi.add_apply,step_self] at q
    exact one_ne_zero (add_left_cancel (q.trans (add_zero _).symm))
  have ne (x : Lattice (N*2)) : (x,k) ≠ (z,l) := fun b => h (congrArg Prod.snd b)
  by_cases a : y+unitStep k=z
  · subst z
    rw [if_pos (Or.inl rfl)]
    have e : plaquette (disturb U (y+unitStep k,l) g) y k l =
        U (y,k)*g*(U (y,k))⁻¹ * plaquette U y k l := by
      simp only [plaquette,disturb,Function.update_of_ne (ne _),Function.update_self,
        Function.update_of_ne (show (y,l) ≠ (y+unitStep k,l) from fun q => n (congrArg Prod.fst q.symm))]
      group
    rw [e,p,mul_one,size_conj]
  by_cases b : y=z
  · subst z
    rw [if_pos (Or.inr rfl)]
    have e : plaquette (disturb U (y,l) g) y k l = plaquette U y k l*g⁻¹ := by
      simp only [plaquette,disturb,Function.update_of_ne (ne _),Function.update_self,
        Function.update_of_ne (show (y+unitStep k,l) ≠ (y,l) from fun q => n (congrArg Prod.fst q))]
      group
    rw [e,p,one_mul,size_inv]
  rw [if_neg (not_or.mpr ⟨a,b⟩)]
  have e : plaquette (disturb U (z,l) g) y k l = plaquette U y k l := by
    simp only [plaquette,disturb,Function.update_of_ne (ne _),
      Function.update_of_ne (show (y+unitStep k,l) ≠ (z,l) from fun q => a (congrArg Prod.fst q)),
      Function.update_of_ne (show (y,l) ≠ (z,l) from fun q => b (congrArg Prod.fst q))]
  rw [e,p]
  exact norm_eq_zero.mpr (sub_self _)

theorem changed (x : Lattice N) {i j : Fin 4} (h : i≠j) (g : SU2) :
    size (plaquette (disturb U (fineSite x+unitStep i,j) g) (fineSite x) i j) = size g := by
  rw [move flatU _ h,if_pos (Or.inl rfl)]

lemma radius (e : Lattice (N*2) × Fin 4) (g : SU2) (y : Lattice (N*2)) {k l : Fin 4}
    (h : k ≠ l) :
    size (plaquette (disturb U e g) y k l) = size g ∨
      size (plaquette (disturb U e g) y k l) = 0 := by
  obtain ⟨z,m⟩ := e
  by_cases a : m=l
  · subst m
    rw [move flatU _ h]
    split <;> simp
  by_cases b : m=k
  · subst m
    rw [plaquette_flip _ _ l k,size_inv,move flatU _ h.symm]
    split <;> simp
  have eq : plaquette (disturb U (z,m) g) y k l = plaquette U y k l := by
    have nk (x : Lattice (N*2)) : (x,k) ≠ (z,m) := fun q => b (congrArg Prod.snd q.symm)
    have nl (x : Lattice (N*2)) : (x,l) ≠ (z,m) := fun q => a (congrArg Prod.snd q.symm)
    simp only [plaquette,disturb,Function.update_of_ne (nk _),Function.update_of_ne (nl _)]
  right
  rw [eq,flatU]
  exact norm_eq_zero.mpr (sub_self _)

/-- The same cutoff works for the disturbance at every volume. -/
theorem allowed (β : ℝ) {c : SU2 → ℝ} (hc : IsCutoff c)
    (e : Lattice (N*2) × Fin 4) {g : SU2} (hg : 0 < c g) :
    0 < wilsonWeight β c (disturb U e g) := by
  have same (u v : SU2) (p : size u = size v) : c u=c v := by
    obtain ⟨f,_,r⟩ := hc.smooth
    rw [r,r,Wilson.trace_loss,Wilson.trace_loss,p]
  apply Finset.prod_pos
  rintro ⟨y,k,l⟩ _
  split
  · rename_i h
    apply mul_pos (Real.exp_pos _)
    rcases radius flatU e g y (show k≠l from ne_of_lt h) with a|b
    · rwa [same _ _ a]
    rw [same _ 1 (b.trans (norm_eq_zero.mpr (sub_self _)).symm)]
    exact hc.one
  exact one_pos

end
end Paper.FlatMode
