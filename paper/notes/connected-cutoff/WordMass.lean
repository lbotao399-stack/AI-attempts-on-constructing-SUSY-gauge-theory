import WordPair

/-! # Mass estimates for reflected gluino words

The reflected half has the same word length and a unit scalar phase.
The coefficient bound keeps the two evaluations of the gauge field
separate. It applies without support or parity restrictions.
-/
namespace Paper.Reflection
open Occupied YM.CF.Reflect
attribute [local instance] componentOrder
noncomputable section
variable {N : ℕ+} {ι : Type*} (cut : Lattice N)

theorem reflectionSign_norm (p : Component N) : ‖reflectionSign cut p‖ = 1 := by
  have h := congrArg norm (reflectionSign_sq cut p)
  rw [norm_mul,norm_one] at h
  nlinarith only [h,norm_nonneg (reflectionSign cut p)]

theorem reflected_word_phase (v : List (Component N)) :
    ∃ (z : ℂ) (w : List (Component N)), ‖z‖ = 1 ∧ w.length = v.length ∧
      (v.map (reflectedGluino cut)).prod = z • word w := by
  induction v with
  | nil => exact ⟨1,[],norm_one,rfl,by simp [word]⟩
  | cons p v ih =>
    obtain ⟨z,w,hz,hw,he⟩ := ih
    let q : Component N := (coarseMirror p.1,Fin.rev p.2.1,p.2.2)
    let a := Complex.I * reflectionSign cut (timeComponent (mirrorEquiv N) p) *
      realForm (Fin.rev p.2.1) (timeSpin p.2.1)
    have h (t : Fin 4) : ‖realForm (Fin.rev t) (timeSpin t)‖ = 1 := by
      fin_cases t <;> simp [realForm,Fin.rev,timeSpin]
    refine ⟨a*z,q::w,?_,by simp only [List.length_cons,hw],?_⟩
    · simp only [a,norm_mul,Complex.norm_I,reflectionSign_norm,h,hz,one_mul]
    · rw [List.map_cons,List.prod_cons,he,
        show reflectedGluino cut p = a • gluino q from rfl,
        show word (q::w) = gluino q * word w from rfl,
        smul_mul_assoc,mul_smul_comm,smul_smul]

theorem reflected_word_bound (f : Grassmann N →ₗ[ℂ] ℂ) {r M : ℝ}
    (hf : ∀ w : List (Component N), ‖f (word w)‖ ≤ r^w.length * M)
    (v w : List (Component N)) :
    ‖f ((v.map (reflectedGluino cut)).prod * word w)‖ ≤ r^v.length * r^w.length * M := by
  obtain ⟨z,u,hz,hu,he⟩ := reflected_word_phase cut v
  rw [he,smul_mul_assoc,map_smul,norm_smul,hz,one_mul,← word_append]
  simpa only [List.length_append,hu,pow_add] using hf (u ++ w)

variable (s : Finset ι) (l : ι → List (Component N)) (c : ι → C(GaugeField (N*2), ℂ))
    (b : Bool)

theorem wordPair_bound (U : GaugeField (N*2)) (f : Grassmann N →ₗ[ℂ] ℂ) {r M : ℝ}
    (hf : ∀ w : List (Component N), ‖f (word w)‖ ≤ r^w.length * M) :
    ‖f (wordPair cut s l c b U)‖ ≤
      ((∑ i ∈ s, ‖c i (mirrorFineLinks U)‖ * r^(l i).length) *
       (∑ i ∈ s, ‖c i U‖ * r^(l i).length)) * M := by
  have h : ‖chord b‖ = 1 := by cases b <;> simp [chord]
  rw [wordPair,map_smul,norm_smul,h,one_mul,Finset.sum_mul,map_sum]
  conv_rhs => rw [Finset.sum_mul,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.mul_sum,map_sum]
  conv_rhs => rw [Finset.mul_sum,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [smul_mul_assoc,mul_smul_comm,map_smul,map_smul,norm_smul,norm_star,norm_smul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (reflected_word_bound cut f hf (l i) (l j)) (norm_nonneg (c j U)))
    (norm_nonneg (c i (mirrorFineLinks U)))).trans ?_
  exact le_of_eq (by ring)

private theorem tame_word_coeff {a : GaugeField (N*2) → ℂ} (ha : Continuous a)
    (v : Grassmann N) : Tame fun U => a U • v := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn ha.continuousOn
  exact Tame.smul ha.measurable ⟨C,fun U => hC U (Set.mem_univ U)⟩ (tame_const v)

theorem wordPair_tame : Tame (wordPair cut s l c b) := by
  have hn : Tame fun U => ∑ i ∈ s, star (c i (mirrorFineLinks U)) •
      ((l i).map (reflectedGluino cut)).prod :=
    Tame.sum s (f := fun i U => star (c i (mirrorFineLinks U)) •
      ((l i).map (reflectedGluino cut)).prod) fun i =>
        tame_word_coeff ((c i).continuous.comp (mirrorFineLinks_continuous N)).star _
  have hp : Tame fun U => ∑ i ∈ s, c i U • word (l i) :=
    Tame.sum s (f := fun i U => c i U • word (l i)) fun i =>
      tame_word_coeff (c i).continuous _
  exact Tame.smul (c := fun _ : GaugeField (N*2) => chord b) measurable_const
    ⟨‖chord b‖,fun _ => le_rfl⟩ (Tame.mul hn hp)

end
end Paper.Reflection
