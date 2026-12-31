import ChargeLimit.Geometry

/-! Extend the *single-field* Wightman axioms to entire compact words,
including arbitrary linear combinations of adjoints of fixed parity. -/
noncomputable section
open Paper
open scoped InnerProductSpace
namespace ChargeLimit.Physical
variable {T : QuantumTheory} {a b : Spatial} {r : ℝ}
  {p q t : Bool} {A B C D : Op T}

inductive LocalAt (T : QuantumTheory) (a : Spatial) (r : ℝ) : Bool → Op T → Prop where
  | one : LocalAt T a r false 1
  | zero (p : Bool) : LocalAt T a r p 0
  | field (l : Paper.Field) {f : Test} (h : Within a r f) :
      LocalAt T a r (parity l) (T.field l f)
  | smul {p : Bool} {A : Op T} (z : ℂ) (h : LocalAt T a r p A) : LocalAt T a r p (z • A)
  | add {p : Bool} {A B : Op T} (h : LocalAt T a r p A) (k : LocalAt T a r p B) : LocalAt T a r p (A+B)
  | mul {p q : Bool} {A B : Op T} (h : LocalAt T a r p A) (k : LocalAt T a r q B) :
      LocalAt T a r (xor p q) (A*B)

lemma LocalAt.sum {ι : Type*} (s : Finset ι) {f : ι → Op T}
    (hf : ∀ i ∈ s, LocalAt T a r p (f i)) : LocalAt T a r p (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using LocalAt.zero (T:=T) (a:=a) (r:=r) p
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact .add (hf i (by simp)) (ih fun j hj => hf _ (Finset.mem_insert_of_mem hj))

lemma conjugation_zero (l m : Paper.Field) (h : parity m ≠ parity l) :
    conjugation l m = 0 := by
  cases l <;> cases m <;> simp [parity,conjugation] at h ⊢

theorem LocalAt.dagger_field (T : QuantumTheory) (l : Paper.Field) {f : Test}
    (h : Within a r f) : LocalAt T a r (parity l) (dagger T l f) := by
  unfold dagger
  apply LocalAt.sum
  intro m _
  by_cases he : parity m = parity l
  · rw [← he]
    exact .smul _ (.field m fun x hx => h x (by rwa [mirror_support] at hx))
  · rw [conjugation_zero _ _ he,zero_smul]
    exact .zero _

theorem local_products (T : QuantumTheory) (n : ℕ) (w : Word) :
    LocalAt T 0 (2*radius n) (grade w) (product T (truncate n w)) ∧
    LocalAt T 0 (2*radius n) (grade w) (reverseProduct T (truncate n w)) := by
  induction w with
  | nil => exact ⟨.one,.one⟩
  | cons e w ih =>
    rcases e with ⟨l,f⟩
    refine ⟨.mul (.field l (Within.cut n f)) ih.1, ?_⟩
    have h := ih.2.mul (LocalAt.dagger_field T l (Within.cut n f))
    rw [Bool.xor_comm] at h
    exact h

def Swap (p q : Bool) (A B : Op T) : Prop := A*B = sign (p && q) • (B*A)

lemma Swap.symm (h : Swap p q A B) : Swap q p B A := by
  unfold Swap at *
  rw [h,Bool.and_comm q p,smul_smul,sign_sq,one_smul]

lemma Swap.smul (h : Swap p q A B) (z : ℂ) : Swap p q (z • A) B := by
  unfold Swap at *
  rw [smul_mul_assoc,h,mul_smul_comm,smul_comm z]

lemma Swap.add (h : Swap p q A B) (k : Swap p q C B) : Swap p q (A+C) B := by
  unfold Swap at *
  rw [add_mul,h,k,mul_add,smul_add]

lemma Swap.mul (h : Swap p q A B) (k : Swap t q C B) : Swap (xor p t) q (A*C) B := by
  have he : sign (xor p t && q) = sign (t && q) * sign (p && q) := by
    cases p <;> cases t <;> cases q <;> simp [sign]
  unfold Swap at *
  rw [mul_assoc,k,mul_smul_comm,← mul_assoc,h,smul_mul_assoc,smul_smul,he,mul_assoc]

lemma Swap.one (B : Op T) (q : Bool) : Swap false q (1 : Op T) B := by simp [Swap,sign]
lemma Swap.zero (B : Op T) (p q : Bool) : Swap p q (0 : Op T) B := by simp [Swap]

lemma LocalAt.swap_field (W : Kinematics T) (hr : 0 < r) (hab : 6*r ≤ ‖a-b‖)
    (h : LocalAt T a r p A) (m : Paper.Field) {g : Test} (hg : Within b r g) :
    Swap p (parity m) A (T.field m g) := by
  induction h with
  | one => exact Swap.one _ _
  | zero => exact Swap.zero _ _ _
  | @field l f hf =>
    apply LinearMap.ext
    intro u
    have hc := W.local_ l m f g
      (fun x hx y hy => spacelike hr hab (hf _ hx) (hg _ hy)) u
    cases l <;> cases m <;> simpa [Module.End.mul_apply,Paper.Field.fermionic,parity,sign] using hc
  | smul z _ ih => exact ih.smul z
  | add _ _ ih ik => exact ih.add ik
  | mul _ _ ih ik => exact ih.mul ik

theorem LocalAt.swap (W : Kinematics T) (hr : 0 < r) (hab : 6*r ≤ ‖a-b‖)
    (h : LocalAt T a r p A) (k : LocalAt T b r q B) : Swap p q A B := by
  induction h with
  | one => exact Swap.one _ _
  | zero => exact Swap.zero _ _ _
  | field l hf =>
    exact (k.swap_field W hr (by rwa [norm_sub_rev]) l hf).symm
  | smul z _ ih => exact ih.smul z
  | add _ _ ih ik => exact ih.add ik
  | mul _ _ ih ik => exact ih.mul ik

/-- The translated operator is constructed in the same polynomial algebra. -/
theorem LocalAt.translate (W : Kinematics T) (h : LocalAt T 0 r p A) (a : Spatial) :
    ∃ B : Op T, LocalAt T a r p B ∧ ∀ u, move W a (A u) = B (move W a u) := by
  induction h with
  | one => exact ⟨1,.one,fun _ => rfl⟩
  | zero p => exact ⟨0,.zero p,fun _ => map_zero _⟩
  | field l hf => exact ⟨_,.field l (hf.move a),move_field W a l _⟩
  | smul z _ ih =>
    obtain ⟨B,hB,he⟩ := ih
    exact ⟨_,.smul z hB,fun u => by simp only [LinearMap.smul_apply,map_smul,he]⟩
  | add _ _ ih ik =>
    obtain ⟨B,hB,he⟩ := ih
    obtain ⟨D,hD,hf⟩ := ik
    exact ⟨_,.add hB hD,fun u => by simp only [LinearMap.add_apply,map_add,he,hf]⟩
  | mul _ _ ih ik =>
    obtain ⟨B,hB,he⟩ := ih
    obtain ⟨D,hD,hf⟩ := ik
    exact ⟨_,.mul hB hD,fun u => by simp only [Module.End.mul_apply,he,hf]⟩

def Graded (W : Kinematics T) (p : Bool) (A : Op T) : Prop :=
  ∀ u, act W 0 turn (A u) = sign p • A (act W 0 turn u)

variable {W : Kinematics T}

lemma Graded.smul (h : Graded W p A) (z : ℂ) : Graded W p (z • A) := by
  intro u
  simp only [LinearMap.smul_apply,map_smul,h u,smul_comm z (sign p)]

lemma Graded.add (h : Graded W p A) (k : Graded W p B) : Graded W p (A+B) := by
  intro u
  simp only [LinearMap.add_apply,map_add,h u,k u,smul_add]

lemma Graded.mul (h : Graded W p A) (k : Graded W q B) : Graded W (xor p q) (A*B) := by
  intro u
  simp only [Module.End.mul_apply,h _,k _,map_smul,smul_smul,sign_xor]

lemma LocalAt.graded (W : Kinematics T) (h : LocalAt T a r p A) : Graded W p A := by
  induction h with
  | one => intro u; simp [sign]
  | zero => intro u; simp
  | field l _ => exact turn_field W l _
  | smul z _ ih => exact ih.smul z
  | add _ _ ih ik => exact ih.add ik
  | mul _ _ ih ik => exact ih.mul ik

lemma even_odd (h : Graded W false A) (k : Graded W true B) :
    ⟪(A (vacuum W) : T.H),(B (vacuum W) : T.H)⟫_ℂ = 0 := by
  have he : ⟪(act W 0 turn (A (vacuum W)) : T.H),(act W 0 turn (B (vacuum W)) : T.H)⟫_ℂ =
      ⟪(A (vacuum W) : T.H),(B (vacuum W) : T.H)⟫_ℂ :=
    (T.poincare 0 turn).inner_map_map _ _
  rw [h _,k _,fixed] at he
  simp only [sign,Bool.false_eq_true,if_false,if_true,one_smul,neg_one_smul,Submodule.coe_neg,
    inner_neg_right] at he
  exact neg_eq_self.mp he

lemma Adj.translated (hadj : Adj A B) (a : Spatial)
    (h : ∀ u, move W a (A u) = C (move W a u))
    (k : ∀ u, move W a (B u) = D (move W a u)) : Adj C D := by
  have ht (u v : T.domain) :
      ⟪(D (move W a u) : T.H),(move W a v : T.H)⟫_ℂ =
      ⟪(move W a u : T.H),(C (move W a v) : T.H)⟫_ℂ := by
    rw [← k,← h]
    simp only [Physical.move,act_val,LinearIsometryEquiv.inner_map_map,hadj _ _]
  intro u v
  have he (x : T.domain) : move W a (move W (-a) x) = x := by
    simpa using move_inv W (-a) x
  simpa only [he] using ht (move W (-a) u) (move W (-a) v)

/-- Both Gram terms are needed. Graded locality says that their *sum*
vanishes off the enlarged diagonal. -/
theorem odd_separated (W : Kinematics T) (hr : 0 < r) (h : LocalAt T 0 r true A)
    (k : LocalAt T 0 r true B) (hadj : Adj A B) :
    (shifts W).Separated (6*r) (A (vacuum W)) (B (vacuum W)) := by
  intro a b hab
  obtain ⟨Aa,hAa,eAa⟩ := h.translate W a
  obtain ⟨Ba,hBa,eBa⟩ := k.translate W a
  obtain ⟨Ab,hAb,eAb⟩ := h.translate W b
  obtain ⟨Bb,hBb,eBb⟩ := k.translate W b
  have ha := hadj.translated (W:=W) a eAa eBa
  have hb := hadj.translated (W:=W) b eAb eBb
  have hc : Ba * Ab = (-1:ℂ) • (Ab * Ba) := hBa.swap W hr hab hAb
  have he (c : Spatial) : move W c (vacuum W) = vacuum W := fixed W _ _
  change ⟪(move W a (A (vacuum W)) : T.H),(move W b (A (vacuum W)) : T.H)⟫_ℂ +
    ⟪(move W b (B (vacuum W)) : T.H),(move W a (B (vacuum W)) : T.H)⟫_ℂ = 0
  rw [eAa,eAb,eBb,eBa,he,he,ha.symm _ _,hb _ _]
  have hswap : Ba (Ab (vacuum W)) = -Ab (Ba (vacuum W)) := by
    have he' := congrArg (fun L : Op T => L (vacuum W)) hc
    change Ba (Ab (vacuum W)) = (-1:ℂ) • Ab (Ba (vacuum W)) at he'
    rw [neg_one_smul] at he'
    exact he'
  rw [hswap,Submodule.coe_neg,inner_neg_right,neg_add_cancel]

end ChargeLimit.Physical
