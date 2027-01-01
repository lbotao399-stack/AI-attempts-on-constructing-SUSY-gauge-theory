import TotalJets.Relations
import TotalJets.Prescriptions

/-! # Normalized representatives on the new columns -/

noncomputable section
namespace TotalJets
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000

open Filter Topology Function LatticeGap
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.Symmetry
open scoped ContDiff
variable {n : ℕ} {P Q : Raw} {μ ν : Fin 4}
open GoT hiding eps
open LatticeDag LatticeDag.OneMap DerivativeFields
variable {tr : Trajectory} {R : Renormalization tr} {F : Fam} {γ : List (Fin 4)}
variable {V W : Label} {i N : ℕ}

/-! A fixed plainFam polynomial satisfies the original all-period coefficient bound in its own filtration. -/

variable {m k : ℕ} {T A : Label →ₗ[ℂ] Fam}


theorem absent {l : List Factor} (h : P ∈ rawDim n) (e : n < wordWeight l) :
    coeff l P = 0 := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨a,-,hw,rfl⟩ := h
    have ne : a ≠ l := by rintro rfl; omega
    rw [coeff_word,if_neg ne]
  | zero => simp [coeff]
  | add _ _ _ _ a b => rw [OneMap.coeff_add,a,b,add_zero]
  | smul c _ _ a => rw [OneMap.coeff_smul,a,mul_zero]

theorem fixed_bound (tr : Trajectory) (z : ℂ) {u : ℝ} (h : 0 ≤ u) :
    ∃ C : ℝ, ∀ N, ‖z‖ ≤ C * tr.a N ^ (-u) := by
  obtain ⟨c,hc⟩ := (tr.a_lim.rpow_const (Or.inr h)).bddAbove_range
  refine ⟨‖z‖ * c,fun N => ?_⟩
  rw [Real.rpow_neg (tr.a_pos N).le, ← div_eq_mul_inv,
    le_div_iff₀ (Real.rpow_pos_of_pos (tr.a_pos N) u)]
  exact mul_le_mul_of_nonneg_left (hc ⟨N,rfl⟩) (norm_nonneg _)

/-- A single bare term with undifferentiated test function. -/
def plainFam : Raw →ₗ[ℂ] Fam where
  toFun P _ _ := Finsupp.single [] P
  map_add' P Q := by funext i N; simp only [Pi.add_apply,Finsupp.single_add]
  map_smul' c P := by funext i N; exact (Finsupp.smul_single _ _ _).symm

theorem plainFam_apply (P : Raw) (i N : ℕ) : plainFam P i N = Finsupp.single [] P := rfl

theorem plainFam_good (tr : Trajectory) (h : P ∈ polyDim n) : OneMap.Good tr n (plainFam P) := by
  constructor
  · intro i N γ
    cases γ <;> simp [plainFam_apply,h]
  intro γ l ε he
  cases γ with
  | cons μ γ =>
    exact ⟨0,fun i N => by simp [plainFam_apply,coeff]⟩
  | nil =>
    by_cases e : wordWeight l ≤ n
    · have a : (wordWeight l:ℝ) ≤ n := by exact_mod_cast e
      obtain ⟨C,g⟩ := fixed_bound tr (coeff l P)
        (show 0 ≤ ε + ((n:ℝ) - wordWeight l)/2 by linarith)
      refine ⟨C,fun i N => ?_⟩
      simpa only [plainFam_apply,Finsupp.single_eq_same,List.length_nil,Nat.cast_zero,
        mul_zero,sub_zero,neg_add,neg_zero,add_zero,sub_eq_add_neg] using g N
    have z := absent h.1 (lt_of_not_ge e)
    exact ⟨0,fun i N => by simp [plainFam_apply,z]⟩

/-! Sections through the original classical quotient with the correct engineering cost. -/

variable {m k : ℕ} {T A : Label →ₗ[ℂ] Fam}
variable {U : Current}
variable {p : Module.End ℂ Label}
variable {B : Label →ₗ[ℂ] Fam}
variable {q : ℕ → Module.End ℂ Label} {J : ℕ → Renormalization tr}
variable {M : ℕ → Label →ₗ[ℂ] Fam}
variable {r : ℕ}


theorem representative (n : ℕ) : ∃ L : Label →ₗ[ℂ] Raw,
    (∀ V, L V ∈ polyDim n) ∧ ∀ V ∈ Label.dim n, V.val = classicalZero.mkQ (L V) := by
  obtain ⟨p,⟨hp,ep⟩,-⟩ := OneMap.exists_proj n
  let f := classicalZero.mkQ.comp (polyDim n).subtype
  let d := labels.subtype.comp p
  have hd : ∀ V, d V ∈ LinearMap.range f := by
    intro V
    obtain ⟨P,hP,hV⟩ := hp V
    exact ⟨⟨P,hP⟩,hV⟩
  let g := d.codRestrict (LinearMap.range f) hd
  obtain ⟨u,hu⟩ := f.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_rangeRestrict _)
  refine ⟨(polyDim n).subtype.comp (u.comp g),fun V => (u (g V)).property,?_⟩
  intro V hV
  have e : f.rangeRestrict (u (g V)) = g V := LinearMap.ext_iff.mp hu (g V)
  have eq : f (u (g V)) = (p V).val := congrArg Subtype.val e
  rw [ep V hV] at eq
  exact eq.symm

def RawSeed (tr : Trajectory) (n : ℕ) (p : Module.End ℂ Label) (T : Label →ₗ[ℂ] Fam) : Prop :=
  IsRen tr T ∧ ∀ V ∈ Label.dim (n+2), p V = 0 →
    ∃ P, T V = plainFam P ∧ V.val = classicalZero.mkQ P

theorem zero_good (tr : Trajectory) (m : ℕ) : OneMap.Good tr m 0 :=
  ⟨fun _ _ _ => zero_mem _,fun _ _ _ _ => ⟨0,fun _ _ => by simp [coeff]⟩⟩

theorem seed_data (tr : Trajectory) (s : Split n p) : ∃ T, RawSeed tr n p T := by
  obtain ⟨L,h,e⟩ := representative (n+2)
  refine ⟨plainFam ∘ₗ L ∘ₗ (LinearMap.id - p),?_,?_⟩
  · intro m V hV
    change OneMap.Good tr m (plainFam (L (V - p V)))
    by_cases hm : m ≤ n+1
    · rw [s.old (OneMap.dim_mono hm hV),sub_self,map_zero,map_zero]
      exact zero_good _ _
    exact good_raise (plainFam_good tr (h _)) (by omega)
  intro V hV z
  refine ⟨L V,?_,e V hV⟩
  change plainFam (L (V - p V)) = _
  rw [z,sub_zero]

/-! The finite mean respects the bare representative on the selected columns. -/

variable {m k : ℕ} {T A : Label →ₗ[ℂ] Fam}
variable {U : Current}
variable {p : Module.End ℂ Label}
variable {B : Label →ₗ[ℂ] Fam}
variable {q : ℕ → Module.End ℂ Label} {J : ℕ → Renormalization tr}
variable {M : ℕ → Label →ₗ[ℂ] Fam}
variable {r : ℕ}


theorem plainFam_par (P : Raw) : fpar (plainFam P) = plainFam (par P) := by
  funext i N
  ext1 γ
  cases γ <;> simp [fpar_apply,plainFam_apply]

theorem plainFam_refl (a : Fin 4) (P : Raw) :
    frefl a (plainFam P) = plainFam (refl a P) := by
  funext i N
  ext1 γ
  cases γ <;> simp [frefl_apply,plainFam_apply,sign]

theorem mean_reps (hp : V.1 = classicalZero.mkQ P) (hq : V.1 = classicalZero.mkQ Q) :
    ∃ A, (1/2:ℂ) • (plainFam P + plainFam Q) = plainFam A ∧
      V.1 = classicalZero.mkQ A := by
  refine ⟨(1/2:ℂ) • (P+Q),by rw [map_smul,map_add],?_⟩
  rw [map_smul,map_add,← hp,← hq,← two_smul ℂ,smul_smul]
  norm_num

theorem seed_par (s : Split n p) (h : RawSeed tr n p T) :
    RawSeed tr n p (OneMap.mean labelOps.p famOps.p T) := by
  constructor
  · intro m V hV
    exact OneMap.Good.smul _ ((h.1 _ _ hV).add ((h.1 _ _ (lpar_dim hV)).par))
  intro V hV z
  obtain ⟨P,hP,e⟩ := h.2 V hV z
  obtain ⟨Q,hQ,f⟩ := h.2 _ (lpar_dim hV) (by rw [s.par,z,map_zero])
  have g := lpar_mk _ _ f
  rw [lpar_lpar] at g
  change ∃ A, (1/2:ℂ) • (T V + fpar (T (lpar V))) = plainFam A ∧ _
  rw [hP,hQ,plainFam_par]
  exact mean_reps e g

theorem seed_refl (s : Split n p) (a : Fin 4) (h : RawSeed tr n p T) :
    RawSeed tr n p (OneMap.mean (labelOps.r a) (famOps.r a) T) := by
  constructor
  · intro m V hV
    exact OneMap.Good.smul _ ((h.1 _ _ hV).add ((h.1 _ _ (lrefl_dim a hV)).refl a))
  intro V hV z
  obtain ⟨P,hP,e⟩ := h.2 V hV z
  obtain ⟨Q,hQ,f⟩ := h.2 _ (lrefl_dim a hV) (by rw [s.refl,z,map_zero])
  have g := lrefl_mk a _ _ f
  rw [lrefl_lrefl] at g
  change ∃ A, (1/2:ℂ) • (T V + frefl a (T (lrefl a V))) = plainFam A ∧ _
  rw [hP,hQ,plainFam_refl]
  exact mean_reps e g

theorem seed_exists (tr : Trajectory) (s : Split n p) :
    ∃ R : Renormalization tr, OneMap.Covariant R ∧ RawSeed tr n p (fam R) := by
  obtain ⟨T,h⟩ := seed_data tr s
  obtain ⟨A,a,r,b⟩ := OneMap.exists_mean labelOps famOps (RawSeed tr n p)
    (fun _ g => seed_par s g) (fun μ _ g => seed_refl s μ g) T h
  obtain ⟨R,e⟩ := a.1.exists_ren
  exact ⟨R,⟨by rw [e]; exact r,by rw [e]; exact b⟩,e.symm ▸ a⟩

#print axioms TotalJets.absent
#print axioms TotalJets.fixed_bound
#print axioms TotalJets.plainFam
#print axioms TotalJets.plainFam_apply
#print axioms TotalJets.plainFam_good
#print axioms TotalJets.representative
#print axioms TotalJets.RawSeed
#print axioms TotalJets.zero_good
#print axioms TotalJets.seed_data
#print axioms TotalJets.plainFam_par
#print axioms TotalJets.plainFam_refl
#print axioms TotalJets.mean_reps
#print axioms TotalJets.seed_par
#print axioms TotalJets.seed_refl
#print axioms TotalJets.seed_exists

end TotalJets
end
