import TargetReconstruction.Statements.AuxiliarySplit
import TargetReconstruction.Auxiliary.Halves

namespace TargetReconstruction.Step05
open Paper Matrix Halves
open scoped ComplexConjugate
noncomputable section
namespace BerezinGram

section Words
variable {n : Type} [Fintype n] [DecidableEq n]

omit [Fintype n] in
lemma word_cons (p : n) (l : List n) : word (p::l) = gen p * word l := by
  simp [word]

/-- Reordering a word only introduces a real, nonzero scalar. -/
lemma perm_word {l k : List n} (h : l.Perm k) :
    ∃ r : ℝ, r ≠ 0 ∧ word l = (r : ℂ) • word k := by
  induction h with
  | nil => exact ⟨1,one_ne_zero,by simp⟩
  | cons p _ ih =>
    obtain ⟨r,hr,e⟩ := ih
    exact ⟨r,hr,by rw [word_cons, word_cons, e, mul_smul_comm]⟩
  | swap p q l =>
    refine ⟨-1, by norm_num, ?_⟩
    simp only [word_cons, ← mul_assoc, Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul]
    rw [gen_swap q p, neg_mul]
  | trans _ _ ih ik =>
    obtain ⟨r,hr,e⟩ := ih
    obtain ⟨s,hs,f⟩ := ik
    exact ⟨r*s,mul_ne_zero hr hs,by rw [e,f,smul_smul,Complex.ofReal_mul]⟩

/-- Dropping a missing variable fixes the word but has determinant zero. -/
lemma missing {p : n} {l : List n} (hp : p ∉ l) : berezinOn (word l) = 0 := by
  let d : n → ℂ := fun i => if p = i then 0 else 1
  have fix : Paper.subst (diagonal d) (word l) = word l := by
    induction l with
    | nil => simp [word]
    | cons q l ih =>
      rw [List.mem_cons, not_or] at hp
      rw [word_cons, map_mul, subst_diagonal, ih hp.2, show d q = 1 from if_neg hp.1, one_smul]
  have e := berezin_subst (diagonal d) (word l)
  rw [fix, det_diagonal, Finset.prod_eq_zero (Finset.mem_univ p) (show d p = 0 from if_pos rfl),
    zero_mul] at e
  exact e

end Words

variable {N : ℕ+} {θ : Grassmann N → Grassmann N}

def inside (l : List (Component N)) : Prop := ∀ p ∈ l, past p.1

/-- It suffices to test a linear property on words in the half. -/
lemma half_induction {P : Grassmann N → Prop}
    (base : ∀ l, inside l → P (word l))
    (add : ∀ x y, P x → P y → P (x + y))
    (smul : ∀ (c : ℂ) x, P x → P (c • x))
    {x : Grassmann N} (hx : x ∈ halfSites N) : P x := by
  let Q (y : Grassmann N) := ∀ l, inside l → P (y * word l)
  have aux : ∀ y, Q y → Q (y * x) := by
    unfold halfSites at hx
    induction hx using Algebra.adjoin_induction with
    | mem z hz =>
      obtain ⟨x,α,a,hx,rfl⟩ := hz
      intro y hy l hl
      rw [mul_assoc]
      change P (y * (gen (x,α,a) * word l))
      rw [← word_cons]
      apply hy
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact (past_iff x).mpr hx
      · exact hl p hp
    | algebraMap c =>
      intro y hy l hl
      rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc]
      exact smul _ _ (hy l hl)
    | add x z _ _ ih iz =>
      intro y hy l hl
      rw [mul_add, add_mul]
      exact add _ _ (ih y hy l hl) (iz y hy l hl)
    | mul x z _ _ ih iz =>
      intro y hy
      rw [← mul_assoc]
      exact iz _ (ih y hy)
  have e := aux 1 (fun l hl => by rw [one_mul]; exact base l hl) [] (by simp [inside])
  simpa [word] using e

def other (l : List (Component N)) := (l.map reflect).reverse

lemma mirror_word (h : IsMirror θ) (l : List (Component N)) :
    ∃ r : ℝ, r ≠ 0 ∧ θ (word l) = (r : ℂ) • word (other l) := by
  induction l with
  | nil => exact ⟨1,one_ne_zero,by simp [word, other, h.one]⟩
  | cons p l ih =>
    obtain ⟨r,hr,e⟩ := ih
    refine ⟨r * sign p.2.1, mul_ne_zero hr (sign_ne _), ?_⟩
    rw [word_cons, h.mul, e, mirror_gen h, smul_mul_smul_comm, Complex.ofReal_mul,
      show other (p::l) = other l ++ [reflect p] by simp [other], word_append, word_single]

lemma mem_other (l : List (Component N)) (p : Component N) :
    p ∈ other l ↔ reflect p ∈ l := by
  simp only [other, List.mem_reverse, List.mem_map]
  constructor
  · rintro ⟨q,hq,rfl⟩
    rwa [reflect_involutive q]
  · exact fun hp => ⟨_,hp,reflect_involutive p⟩

open scoped Classical in
def indices (N : ℕ+) : List (Component N) :=
  (Finset.univ.filter (fun p : Component N => past p.1)).toList

lemma mem_indices (p : Component N) : p ∈ indices N ↔ past p.1 := by
  classical
  simp [indices]

lemma indices_inside : inside (indices N) := fun p hp => (mem_indices p).mp hp

lemma indices_nodup : (indices N).Nodup := Finset.nodup_toList _

lemma joined_perm (he : Even N.val) :
    (other (indices N) ++ indices N).Perm (List.ofFn (Fintype.equivFin (Component N)).symm) := by
  have e (p : Component N) : p ∈ other (indices N) ↔ ¬past p.1 := by
    rw [mem_other, mem_indices]
    exact exchange he p.1
  have nd : (other (indices N) ++ indices N).Nodup := by
    rw [List.nodup_append]
    refine ⟨List.nodup_reverse.mpr (indices_nodup.map reflect_involutive.injective),
      indices_nodup, ?_⟩
    intro p hp q hq eq
    subst q
    exact (e p).mp hp ((mem_indices p).mp hq)
  refine (List.perm_ext_iff_of_nodup nd
    (List.nodup_ofFn.mpr (Fintype.equivFin _).symm.injective)).mpr fun p => ?_
  rw [List.mem_append, e, mem_indices]
  exact iff_of_true (or_iff_not_imp_left.mpr not_not.mp) (mem_top p)

/-- The common factor is the integral of the two complete words. -/
lemma normalization (he : Even N.val) (h : IsMirror θ) :
    ∃ κ : ℝ, κ ≠ 0 ∧ berezinOn (θ (word (indices N)) * word (indices N)) = κ := by
  obtain ⟨r,hr,e⟩ := mirror_word h (indices N)
  obtain ⟨s,hs,f⟩ := perm_word (joined_perm he)
  refine ⟨r*s,mul_ne_zero hr hs, ?_⟩
  rw [e, smul_mul_assoc, ← word_append, f, map_smul, map_smul]
  change (r : ℂ) • ((s : ℂ) • berezinOn (top : Grass (Component N))) = _
  rw [berezin_top, smul_eq_mul, smul_eq_mul, mul_one, Complex.ofReal_mul]

lemma incomplete (he : Even N.val) (h : IsMirror θ) {l : List (Component N)}
    {p : Component N} (hp : past p.1) (hl : p ∉ l)
    {y : Grassmann N} (hy : y ∈ halfSites N) :
    berezinOn (θ (word l) * y) = 0 ∧ berezinOn (θ y * word l) = 0 := by
  apply half_induction _ _ _ hy
  · intro k hk
    obtain ⟨r,_,e⟩ := mirror_word h l
    obtain ⟨s,_,f⟩ := mirror_word h k
    have hn : ¬past (reflect p).1 := fun hc => (exchange he p.1).mp hc hp
    have a : reflect p ∉ other l ++ k := by
      rw [List.mem_append, mem_other, reflect_involutive p]
      exact not_or.mpr ⟨hl, fun m => hn (hk _ m)⟩
    have b : p ∉ other k ++ l := by
      rw [List.mem_append, mem_other]
      exact not_or.mpr ⟨fun m => hn (hk _ m),hl⟩
    rw [e, f, smul_mul_assoc, smul_mul_assoc, ← word_append, ← word_append, map_smul,
      map_smul, missing a, missing b, smul_zero, smul_zero]
    exact ⟨rfl,rfl⟩
  · intro x z hx hz
    simp only [h.add, add_mul, mul_add, map_add, hx.1, hx.2, hz.1, hz.2, add_zero, and_self]
  · intro c x hx
    simp only [h.smul, smul_mul_assoc, mul_smul_comm, map_smul, hx.1, hx.2, smul_zero, and_self]

lemma word_mem {l : List (Component N)} (hl : inside l) : word l ∈ halfSites N := by
  induction l with
  | nil => exact (halfSites N).one_mem
  | cons p l ih =>
    rw [word_cons]
    exact Subalgebra.mul_mem _ (mem_half (hl p List.mem_cons_self) p.2.1 p.2.2)
      (ih fun q hq => hl q (List.mem_cons_of_mem _ hq))

/-- Modulo words missing a generator, each half has a single coefficient. -/
lemma reduce_half (he : Even N.val) (h : IsMirror θ) {x : Grassmann N}
    (hx : x ∈ halfSites N) :
    ∃ c : ℂ, ∀ y ∈ halfSites N,
      berezinOn (θ x * y) = conj c * berezinOn (θ (word (indices N)) * y) ∧
      berezinOn (θ y * x) = c * berezinOn (θ y * word (indices N)) := by
  apply half_induction _ _ _ hx
  · intro l hl
    by_cases nd : l.Nodup
    · by_cases full : ∀ p : Component N, past p.1 → p ∈ l
      · have perm : l.Perm (indices N) := by
          apply (List.perm_ext_iff_of_nodup nd indices_nodup).mpr
          intro p
          rw [mem_indices]
          exact ⟨hl p,full p⟩
        obtain ⟨r,_,e⟩ := perm_word perm
        refine ⟨r, fun y _ => ?_⟩
        simp only [e, h.smul, smul_mul_assoc, mul_smul_comm, map_smul, smul_eq_mul, and_self]
      · push Not at full
        obtain ⟨p,hp,hm⟩ := full
        refine ⟨0,fun y hy => ?_⟩
        simpa only [map_zero, zero_mul] using incomplete he h hp hm hy
    · have z : θ 0 = 0 := by simpa using h.smul 0 1
      exact ⟨0,fun y _ => by simp [word_repeat nd, z]⟩
  · rintro x z ⟨c,hc⟩ ⟨d,hd⟩
    refine ⟨c+d,fun y hy => ?_⟩
    rw [h.add, add_mul, mul_add, map_add, map_add, map_add, (hc y hy).1, (hc y hy).2,
      (hd y hy).1, (hd y hy).2, add_mul, add_mul]
    exact ⟨rfl,rfl⟩
  · rintro d x ⟨c,hc⟩
    refine ⟨d*c,fun y hy => ?_⟩
    simp only [h.smul, smul_mul_assoc, mul_smul_comm, map_smul, smul_eq_mul,
      (hc y hy).1, (hc y hy).2, map_mul, mul_assoc, and_self]

lemma square (he : Even N.val) (h : IsMirror θ) {κ : ℝ}
    (hk : berezinOn (θ (word (indices N)) * word (indices N)) = κ)
    {x : Grassmann N} (hx : x ∈ halfSites N) :
    ∃ r : ℝ, 0 ≤ r ∧ berezinOn (θ x * x) = (κ * r : ℝ) := by
  obtain ⟨c,hc⟩ := reduce_half he h hx
  refine ⟨Complex.normSq c, Complex.normSq_nonneg c, ?_⟩
  rw [(hc x hx).1, (hc _ (word_mem indices_inside)).2, hk, Complex.ofReal_mul,
    ← Complex.mul_conj]
  ring

/-- Move the entire even pair past the reflected observable. -/
lemma regroup (h : IsMirror θ) {s : ℤˣ} {x y : Grassmann N}
    (hx : OfParity s x) (hy : OfParity s y) (u v : Grassmann N) :
    θ x * y * (θ u * v) = θ (x * u) * (y * v) := by
  rw [← mul_assoc, ← Subalgebra.mem_center_iff.mp (pair_central h hx hy) (θ u), h.mul]
  simp only [mul_assoc]

lemma sum_identity (h : IsMirror θ) {ι : Type} [Fintype ι] {k : ℕ}
    {s : Fin k → ℤˣ} {Y : Fin k → ι → Grassmann N}
    (hy : ∀ a i, Y a i ∈ halfSites N ∧ OfParity (s a) (Y a i))
    (X : ι → Grassmann N) :
    (∑ i, ∑ j, berezinOn ((∑ a, θ (Y a i) * Y a j) * (θ (X i) * X j))) =
      ∑ a, berezinOn (θ (∑ i, Y a i * X i) * ∑ j, Y a j * X j) := by
  simp only [mirror_sum h, Finset.sum_mul, map_sum]
  simp only [Finset.mul_sum, map_sum]
  rw [Finset.sum_comm (f := fun a i => ∑ j, berezinOn (θ (Y a i * X i) * (Y a j * X j)))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => ?_
  rw [regroup h (hy a i).2 (hy a j).2]

end BerezinGram

open BerezinGram in
theorem berezinGram : BerezinGram := by
  intro N θ he h
  obtain ⟨κ,hn,hk⟩ := normalization he h
  refine ⟨κ,hn,?_⟩
  intro ι _ Φ X hg hx
  obtain ⟨k,s,Y,hy,hΦ⟩ := hg
  let Z (a : Fin k) := ∑ i, Y a i * X i
  have hz (a : Fin k) : Z a ∈ halfSites N :=
    Subalgebra.sum_mem _ fun i _ => Subalgebra.mul_mem _ (hy a i).1 (hx i)
  choose r hr e using fun a => square he h hk (hz a)
  refine ⟨∑ a, r a, Finset.sum_nonneg fun a _ => hr a, ?_⟩
  change (∑ i, ∑ j, berezinOn (Φ i j * (θ (X i) * X j))) = _
  simp only [hΦ]
  rw [sum_identity h hy X, Finset.mul_sum, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun a _ => e a


end
end TargetReconstruction.Step05

