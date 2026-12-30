import SourceLocalModulus

/-! A bookkeeping zero-extension outside the compact-word subcarrier.
This is NOT a physical extension to Schwartz tests and need not be linear
on noncompact tests. Every algebra/translation in the connected-log pipeline
commutes exactly with restricting to compact positional words. Consequently
the locked all-word receiver can be reused on this artificial extension,
without supposing the physical source satisfies any noncompact bound. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Step17Prep.Jet
open Step18.Canonical Step17Prep.Product Step17Prep.Subset Step17Prep.Exponent Step17Prep.Log
open Step17Prep.TranslationAverage Filter
open scoped Topology SchwartzMap BigOperators

theorem compactWord_nil : compactWord [] := by simp [compactWord]
theorem compactWord_cons (a : Letter) (w : List Letter) :
    compactWord (a::w) ↔ HasCompactSupport (a.test : Configuration 1→ℂ) ∧ compactWord w := by
  unfold compactWord
  simp only [List.mem_cons,or_imp,forall_and]
  constructor
  · intro h
    exact ⟨h.1 a rfl,h.2⟩
  · intro h
    exact ⟨fun b e => e ▸ h.1,h.2⟩

theorem compactWord_sublist {u w : List Letter} (hw : compactWord w) (h : u.Sublist w) :
    compactWord u := fun a ha => hw a (h.subset ha)

theorem compact_translate_forward (v : Paper.Space) (f : JointTest 1)
    (hf : HasCompactSupport (f : Configuration 1→ℂ)) :
    HasCompactSupport (translateTest v f : Configuration 1→ℂ) := by
  have hK : IsCompact ((fun x : Configuration 1 => x+(fun _ => v)) '' tsupport f) :=
    (show IsCompact (tsupport f) from hf).image (continuous_id.add continuous_const)
  apply hK.of_isClosed_subset (isClosed_tsupport _)
  intro x hx
  have hp : x-(fun _ => v)∈tsupport f :=
    tsupport_comp_subset_preimage (g := (f : Configuration 1→ℂ))
      (f := fun y : Configuration 1 => y-(fun _ => v)) (continuous_id.sub continuous_const) hx
  exact ⟨x-(fun _ => v),hp,sub_add_cancel _ _⟩

theorem compact_translate_iff (v : Paper.Space) (f : JointTest 1) :
    HasCompactSupport (translateTest v f : Configuration 1→ℂ) ↔
      HasCompactSupport (f : Configuration 1→ℂ) := by
  constructor
  · intro h
    have h' := compact_translate_forward (-v) (translateTest v f) h
    simpa only [translateTest_add,neg_add_cancel,translateTest_zero] using h'
  · exact compact_translate_forward v f

theorem compactWord_translate (v : Paper.Space) (w : List Letter) :
    compactWord (w.map (translateLetter v)) ↔ compactWord w := by
  unfold compactWord
  constructor
  · intro h a ha
    have he := h (translateLetter v a) (List.mem_map.mpr ⟨a,ha,rfl⟩)
    change HasCompactSupport (translateTest v a.test : Configuration 1→ℂ) at he
    exact (compact_translate_iff v a.test).mp he
  · intro h a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    change HasCompactSupport (translateTest v b.test : Configuration 1→ℂ)
    exact (compact_translate_iff v b.test).mpr (h b hb)

/-- Each positional split partitions all occurrences, not merely distinct labels;
both output words compact iff the original input word is compact. -/
theorem compactWord_split (w : List Letter) (s : Split Letter) (hs : s∈splits grade w) :
    compactWord s.removed ∧ compactWord s.kept ↔ compactWord w := by
  induction w generalizing s with
  | nil =>
    simp [splits] at hs
    subst s
    simp [compactWord_nil]
  | cons a w ih =>
    simp only [splits,List.mem_append,List.mem_map] at hs
    rcases hs with ⟨p,hp,rfl⟩|⟨p,hp,rfl⟩
    · change compactWord (a::p.removed) ∧ compactWord p.kept ↔ compactWord (a::w)
      rw [compactWord_cons,compactWord_cons, and_assoc,ih p hp]
    · change compactWord p.removed ∧ compactWord (a::p.kept) ↔ compactWord (a::w)
      rw [compactWord_cons,compactWord_cons]
      have he := ih p hp
      tauto

def compactRestrict (F : Coeff Letter) : Coeff Letter := by
  classical
  exact fun w => if compactWord w then F w else 0

theorem compactRestrict_at (F : Coeff Letter) (w : List Letter) (hw : compactWord w) :
    compactRestrict F w=F w := by simp [compactRestrict,hw]
theorem compactRestrict_zero (F : Coeff Letter) (w : List Letter) (hw : ¬compactWord w) :
    compactRestrict F w=0 := by simp [compactRestrict,hw]

@[simp] theorem compactRestrict_nil (F : Coeff Letter) : compactRestrict F []=F [] :=
  compactRestrict_at _ _ compactWord_nil

theorem compactRestrict_even {F : Coeff Letter} (hF : EvenCoeff grade F) :
    EvenCoeff grade (compactRestrict F) := by
  intro w hw
  by_cases h : compactWord w
  · exact hF w (by simpa [compactRestrict,h] using hw)
  · simp [compactRestrict,h] at hw

theorem compactRestrict_one : compactRestrict (oneCoeff : Coeff Letter)=oneCoeff := by
  funext w
  cases w with
  | nil => simp
  | cons a w => simp [compactRestrict,oneCoeff]

theorem compactRestrict_neg (F : Coeff Letter) : compactRestrict (-F)= -compactRestrict F := by
  funext w
  by_cases h : compactWord w <;> simp [compactRestrict,h]

theorem compactRestrict_sub (F G : Coeff Letter) :
    compactRestrict (F-G)=compactRestrict F-compactRestrict G := by
  funext w
  by_cases h : compactWord w <;> simp [compactRestrict,h]

theorem compactRestrict_conv (F G : Coeff Letter) :
    conv grade (compactRestrict F) (compactRestrict G)=compactRestrict (conv grade F G) := by
  funext w
  by_cases hw : compactWord w
  · unfold conv correctedValue compactRestrict
    rw [if_pos hw]
    congr 1
    apply List.map_congr_left
    intro s hs
    obtain ⟨hr,hk⟩ := (compactWord_split w s hs).mpr hw
    simp [hr,hk]
  · rw [compactRestrict_zero _ _ hw]
    unfold conv correctedValue
    have hzero : ((splits grade w).map (fun s => s.sign*compactRestrict F s.removed*compactRestrict G s.kept)) =
        (splits grade w).map (fun _ => (0:ℂ)) := by
      apply List.map_congr_left
      intro s hs
      have hbad := fun h => hw ((compactWord_split w s hs).mp h)
      by_cases h : compactWord s.removed
      · simp [compactRestrict,show ¬compactWord s.kept from fun hk => hbad ⟨h,hk⟩]
      · simp [compactRestrict,h]
    rw [hzero]
    simp

theorem compactRestrict_power (F : Coeff Letter) (n : ℕ) :
    power grade (compactRestrict F) n=compactRestrict (power grade F n) := by
  induction n with
  | zero => simpa only [power] using compactRestrict_one.symm
  | succ n ih => rw [power_succ,power_succ,ih,compactRestrict_conv]

theorem compactRestrict_exp (F : Coeff Letter) :
    actualExp grade (compactRestrict F)=compactRestrict (actualExp grade F) := by
  funext w
  simp only [actualExp,truncExp_apply,compactRestrict_power]
  by_cases hw : compactWord w <;> simp [compactRestrict,hw,actualExp,truncExp_apply]

theorem compactRestrict_log (F : Coeff Letter) :
    actualLog grade (compactRestrict F)=compactRestrict (actualLog grade F) := by
  have he : aug (compactRestrict F)=compactRestrict (aug F) := by
    unfold aug
    rw [compactRestrict_sub,compactRestrict_one]
  funext w
  simp only [actualLog,truncLog_apply,he,compactRestrict_power]
  by_cases hw : compactWord w <;> simp [compactRestrict,hw,actualLog,truncLog_apply,power_succ]

theorem compactRestrict_translated (F : Coeff Letter) (x : Coordinates) :
    translatedCoeff (compactRestrict F) x=compactRestrict (translatedCoeff F x) := by
  classical
  funext w
  unfold translatedCoeff pullback compactRestrict
  rw [if_congr (compactWord_translate _ _) rfl rfl]

/-- Embed compact-only convergence into the locked all-word limit receiver
by a purely formal zero outside the compact carrier. Pointwise convergence,
common modulus, and bounds for those artificial noncompact coefficients are
trivial (all zero). Physical equalities are claimed only on compact words. -/
theorem CompactShiftedZLimit.restricted {a0 : ℝ} {Zn : ℕ → Coeff Letter} {Z : Coeff Letter}
    (h : CompactShiftedZLimit a0 Zn Z) :
    ShiftedZLimit a0 (fun n => compactRestrict (Zn n)) (compactRestrict Z) := by
  constructor
  · intro w x hx
    simp_rw [compactRestrict_translated]
    by_cases hw : compactWord w
    · simpa only [compactRestrict_at _ _ hw] using h.point w hw x hx
    · simpa only [compactRestrict_zero _ _ hw] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℂ)) atTop (𝓝 0))
  · intro w ε hε
    simp_rw [compactRestrict_translated]
    by_cases hw : compactWord w
    · simpa only [compactRestrict_at _ _ hw] using h.equi w hw ε hε
    · exact ⟨1,by norm_num,Filter.Eventually.of_forall (fun n x hx y hy hd => by
        simp [compactRestrict_zero _ _ hw,hε])⟩
  · intro w
    simp_rw [compactRestrict_translated]
    by_cases hw : compactWord w
    · simpa only [compactRestrict_at _ _ hw] using h.bound w hw
    · exact ⟨0,le_rfl,Filter.Eventually.of_forall (fun n x hx => by simp [compactRestrict_zero _ _ hw])⟩

#print axioms compact_translate_iff
#print axioms compactWord_translate
#print axioms compactWord_split
#print axioms compactRestrict_conv
#print axioms compactRestrict_exp
#print axioms compactRestrict_log
#print axioms compactRestrict_translated
#print axioms CompactShiftedZLimit.restricted
end Step17Prep.Jet
