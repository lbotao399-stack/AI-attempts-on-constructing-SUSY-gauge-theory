import CompactJetBounds

/-! A positional product-profile telescoping estimate. The source bound is
used only at the fixed physical ordered label list and common support set,
including one-slot differences. No separately chosen modulus is needed. -/
set_option autoImplicit false
noncomputable section
namespace Step17Prep.Jet
open Step18.Canonical Step17Prep.Product Step17Prep.Exponent Step17Prep.Log Step17Prep.JointDensity
open scoped SchwartzMap Topology BigOperators

def supported (K : Set (Configuration 1)) (w : List Letter) : Prop :=
  ∀ a∈w, tsupport a.test⊆K

def bounded (p : Seminorm ℂ (JointTest 1)) (M : ℝ) (w : List Letter) : Prop :=
  ∀ a∈w, p a.test≤M

def prodJet (p : Seminorm ℂ (JointTest 1)) (w : List Letter) : ℝ :=
  (w.map fun a => p a.test).prod

/-- Exact input from the subtracted, normalized physical source on one fixed
label list and box, for every profile there. In particular, this is NOT just
a bound at the sampled translates of one fixed tuple. -/
def FixedWordBound (F : Coeff Letter) (labels : List Paper.Field) (K : Set (Configuration 1))
    (p : Seminorm ℂ (JointTest 1)) (C : ℝ) : Prop :=
  ∀ w, w.map Letter.label=labels → supported K w → ‖F w‖≤C*prodJet p w

theorem supported_append (K : Set (Configuration 1)) (u v : List Letter) :
    supported K (u++v) ↔ supported K u ∧ supported K v := by
  unfold supported
  simp only [List.mem_append,or_imp,forall_and]

theorem bounded_append (p : Seminorm ℂ (JointTest 1)) (M : ℝ) (u v : List Letter) :
    bounded p M (u++v) ↔ bounded p M u ∧ bounded p M v := by
  unfold bounded
  simp only [List.mem_append,or_imp,forall_and]

theorem prodJet_nonneg (p : Seminorm ℂ (JointTest 1)) (w : List Letter) : 0≤prodJet p w := by
  unfold prodJet
  apply List.prod_nonneg
  intro r hr
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hr
  exact apply_nonneg _ _

theorem prodJet_append (p : Seminorm ℂ (JointTest 1)) (u v : List Letter) :
    prodJet p (u++v) = prodJet p u * prodJet p v := by simp [prodJet]

theorem prodJet_le_pow (p : Seminorm ℂ (JointTest 1)) (M : ℝ) (hM : 0≤M)
    (w : List Letter) (h : bounded p M w) :
    prodJet p w ≤ M^w.length := by
  induction w with
  | nil => simp [prodJet]
  | cons a w ih =>
    change p a.test * prodJet p w ≤ M^(w.length+1)
    rw [pow_succ']
    exact mul_le_mul (h a (by simp)) (ih (fun b hb => h b (by simp [hb])))
      (prodJet_nonneg p w) hM

theorem profile_sub {F : Coeff Letter} (h : ProfileLinear F) (pre post : List Letter)
    (l : Paper.Field) (f g : JointTest 1) :
    F (pre++⟨l,f⟩::post)-F (pre++⟨l,g⟩::post)=F (pre++⟨l,f-g⟩::post) := by
  have he := h.add pre post l (f-g) g
  rw [sub_add_cancel] at he
  exact (eq_sub_iff_add_eq.mpr he.symm).symm

/-- Actual one-slot difference: a single difference profile is charged once,
all spectator profile norms remain in the product. -/
theorem oneSlot_bound {F : Coeff Letter} {labels : List Paper.Field}
    {K : Set (Configuration 1)} {p : Seminorm ℂ (JointTest 1)} {C M δ : ℝ}
    (hlin : ProfileLinear F) (hB : FixedWordBound F labels K p C)
    (hC : 0≤C) (hM : 1≤M) (hδ : 0≤δ)
    (pre post : List Letter) (l : Paper.Field) (f g : JointTest 1)
    (hl : (pre++⟨l,f⟩::post).map Letter.label=labels)
    (hp : supported K pre) (hq : supported K post)
    (hf : tsupport f⊆K) (hg : tsupport g⊆K)
    (hbp : bounded p M pre) (hbq : bounded p M post) (hd : p (f-g)≤δ) :
    ‖F (pre++⟨l,f⟩::post)-F (pre++⟨l,g⟩::post)‖≤C*M^labels.length*δ := by
  rw [profile_sub hlin]
  have hs : supported K (pre++⟨l,f-g⟩::post) :=
    (supported_append K _ _).mpr ⟨hp,fun a ha => by
      rcases List.mem_cons.mp ha with rfl|ha
      · exact diff_support_subset f g hf hg
      · exact hq a ha⟩
  have he : (pre++⟨l,f-g⟩::post).map Letter.label=labels := by simpa using hl
  calc
    _ ≤ C*prodJet p (pre++⟨l,f-g⟩::post) := hB _ he hs
    _ = C*(prodJet p pre * p (f-g)*prodJet p post) := by
      rw [prodJet_append]; simp only [prodJet,List.map_cons,List.prod_cons]; ring
    _ ≤ C*(M^pre.length*δ*M^post.length) := by
      apply mul_le_mul_of_nonneg_left _ hC
      apply mul_le_mul _ (prodJet_le_pow p M (by linarith) post hbq) (prodJet_nonneg p post) (by positivity)
      exact mul_le_mul (prodJet_le_pow p M (by linarith) pre hbp) hd
        (apply_nonneg _ _) (by positivity)
    _ = C*M^(pre.length+post.length)*δ := by rw [pow_add]; ring
    _ ≤ C*M^labels.length*δ := by
      gcongr
      have hl' := congrArg List.length hl
      simp only [List.length_map,List.length_append,List.length_cons] at hl'
      omega

/-- Ordered telescoping on the literal two maps of the same list. Lists may
repeat identical labels/profiles; no quotient by permutations is used. -/
theorem map_telescope {F : Coeff Letter} {labels : List Paper.Field}
    {K : Set (Configuration 1)} {p : Seminorm ℂ (JointTest 1)} {C M δ : ℝ}
    (hlin : ProfileLinear F) (hB : FixedWordBound F labels K p C)
    (hC : 0≤C) (hM : 1≤M) (hδ : 0≤δ)
    (t s : Letter → Letter) (ht : ∀ a,(t a).label=a.label) (hs : ∀ a,(s a).label=a.label)
    (w pre : List Letter) (hl : pre.map Letter.label++w.map Letter.label=labels)
    (hp : supported K pre) (hbp : bounded p M pre)
    (hw : ∀ a∈w, tsupport (t a).test⊆K ∧ tsupport (s a).test⊆K ∧
       p (t a).test≤M ∧ p (s a).test≤M ∧ p ((t a).test-(s a).test)≤δ) :
    ‖F (pre++w.map t)-F (pre++w.map s)‖≤(w.length:ℝ)*(C*M^labels.length*δ) := by
  induction w generalizing pre with
  | nil => simp
  | cons a w ih =>
    obtain ⟨hta,hsa,htb,hsb,hd⟩ := hw a (by simp)
    have hw' : ∀ b∈w, tsupport (t b).test⊆K ∧ tsupport (s b).test⊆K ∧
      p (t b).test≤M ∧ p (s b).test≤M ∧ p ((t b).test-(s b).test)≤δ :=
        fun b hb => hw b (List.mem_cons_of_mem _ hb)
    have hsupp : supported K (w.map t) := by
      intro b hb
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hb
      exact (hw' d hd).1
    have hbd : bounded p M (w.map t) := by
      intro b hb
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hb
      exact (hw' d hd).2.2.1
    have htl : (pre++⟨a.label,(t a).test⟩::w.map t).map Letter.label=labels := by
      simpa only [List.map_append,List.map_cons,List.map_map,Function.comp_def,ht] using hl
    have hta' : t a = ⟨a.label,(t a).test⟩ := by cases h : t a; simpa [h] using ht a
    have hsa' : s a = ⟨a.label,(s a).test⟩ := by cases h : s a; simpa [h] using hs a
    have hone : ‖F (pre++t a::w.map t)-F (pre++s a::w.map t)‖ ≤ C*M^labels.length*δ := by
      rw [hta',hsa']
      exact oneSlot_bound hlin hB hC hM hδ pre (w.map t) a.label _ _
        htl hp hsupp hta hsa hbp hbd hd
    have hprefix : supported K (pre++[s a]) :=
      (supported_append K _ _).mpr ⟨hp,by intro b hb; simp at hb; subst b; exact hsa⟩
    have hprefixB : bounded p M (pre++[s a]) :=
      (bounded_append p M _ _).mpr ⟨hbp,by intro b hb; simp at hb; subst b; exact hsb⟩
    have hprefixL : (pre++[s a]).map Letter.label++w.map Letter.label=labels := by
      simpa [List.map_append,hs,List.append_assoc] using hl
    have hrest := ih (pre++[s a]) hprefixL hprefix hprefixB hw'
    simp only [List.append_assoc,List.singleton_append] at hrest
    simp only [List.map_cons,List.length_cons,Nat.cast_succ]
    calc
      _ ≤ ‖F (pre++t a::w.map t)-F (pre++s a::w.map t)‖+
          ‖F (pre++s a::w.map t)-F (pre++s a::w.map s)‖ := by
        rw [← sub_add_sub_cancel (F (pre++t a::w.map t)) (F (pre++s a::w.map t)) (F (pre++s a::w.map s))]
        exact norm_add_le _ _
      _ ≤ (C*M^labels.length*δ)+(w.length:ℝ)*(C*M^labels.length*δ) := add_le_add hone hrest
      _ = _ := by ring

/-- Uniform norm bound when all profiles of the fixed word are bounded by M. -/
theorem mapped_bound {F : Coeff Letter} {w : List Letter}
    {K : Set (Configuration 1)} {p : Seminorm ℂ (JointTest 1)} {C M : ℝ}
    (hB : FixedWordBound F (w.map Letter.label) K p C) (hC : 0≤C) (hM : 0≤M)
    (t : Letter → Letter) (ht : ∀ a,(t a).label=a.label)
    (hw : ∀ a∈w,tsupport (t a).test⊆K ∧ p (t a).test≤M) :
    ‖F (w.map t)‖≤C*M^w.length := by
  have hl : (w.map t).map Letter.label=w.map Letter.label := by simp [List.map_map,Function.comp_def,ht]
  have hs : supported K (w.map t) := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact (hw b hb).1
  have hd : bounded p M (w.map t) := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact (hw b hb).2
  exact (hB _ hl hs).trans (mul_le_mul_of_nonneg_left
    (by simpa using prodJet_le_pow p M hM (w.map t) hd) hC)

#print axioms profile_sub
#print axioms prodJet_le_pow
#print axioms oneSlot_bound
#print axioms map_telescope
#print axioms mapped_bound
end Step17Prep.Jet
