import UniformLocalized

/-! Geometry of independent fixed physical boxes, and exact zero restriction
to their ordered word subcarrier. The restriction is bookkeeping ONLY,
not a physical extension off this carrier. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open scoped Topology SchwartzMap BigOperators
open Step18.Canonical Step17Prep.Product Step17Prep.Subset Step17Prep.Exponent
open Step17Prep.Log Step17Prep.Jet Step17Prep.TranslationAverage
open Step17Prep.JointDensity Step17Prep.JointRealization Step17Prep.JointUniform
namespace Step17Prep.CorrectedUniform

/-- One letter fits a fixed side-16 physical box of any center. Each
occurrence is independently allowed its own box; no bound on separation. -/
def BoxLetter (a : Letter) : Prop :=
  ∃v : Paper.Space,∀ x∈tsupport a.test,∀μ,|x 0 μ-v μ|≤8

def BoxWord (w : List Letter) : Prop := ∀a∈w,BoxLetter a

theorem boxWord_nil : BoxWord [] := by simp [BoxWord]

theorem boxWord_cons (a : Letter) (w : List Letter) :
    BoxWord (a::w) ↔ BoxLetter a ∧ BoxWord w := by
  unfold BoxWord
  simp

theorem boxWord_sublist {u w : List Letter} (hw : BoxWord w) (h : u.Sublist w) :
    BoxWord u := fun a ha=>hw a (h.subset ha)

theorem boxLetter_translate_forward (v : Paper.Space) (a : Letter)
    (h : BoxLetter a) : BoxLetter (translateLetter v a) := by
  obtain ⟨z,hz⟩ := h
  refine ⟨z+v,?_⟩
  intro x hx μ
  have hp : x-(fun _ : Fin 1=>v)∈tsupport a.test :=
    tsupport_comp_subset_preimage (g := (a.test : Configuration 1→ℂ))
      (f:=fun y : Configuration 1=>y-(fun _=>v)) (continuous_id.sub continuous_const) hx
  have hh := hz _ hp μ
  change |x 0 μ-v μ-z μ|≤8 at hh
  change |x 0 μ-(z μ+v μ)|≤8
  convert hh using 2; ring

theorem boxLetter_translate (v : Paper.Space) (a : Letter) :
    BoxLetter (translateLetter v a) ↔ BoxLetter a := by
  constructor
  · intro h
    simpa only [translateLetter_add,neg_add_cancel,translateLetter_zero] using
      boxLetter_translate_forward (-v) (translateLetter v a) h
  · exact boxLetter_translate_forward v a

theorem boxWord_translate (v : Paper.Space) (w : List Letter) :
    BoxWord (w.map (translateLetter v)) ↔ BoxWord w := by
  unfold BoxWord
  constructor
  · intro h a ha
    exact (boxLetter_translate v a).mp (h _ (List.mem_map.mpr ⟨a,ha,rfl⟩))
  · intro h a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact (boxLetter_translate v b).mpr (h b hb)

theorem boxWord_split (w : List Letter) (s : Split Letter) (hs : s∈splits grade w) :
    BoxWord s.removed ∧ BoxWord s.kept ↔ BoxWord w := by
  induction w generalizing s with
  | nil =>
    simp [splits] at hs
    subst s
    simp [boxWord_nil]
  | cons a w ih =>
    simp only [splits,List.mem_append,List.mem_map] at hs
    rcases hs with ⟨p,hp,rfl⟩|⟨p,hp,rfl⟩
    · change BoxWord (a::p.removed) ∧ BoxWord p.kept ↔ BoxWord (a::w)
      rw [boxWord_cons,boxWord_cons,and_assoc,ih p hp]
    · change BoxWord p.removed ∧ BoxWord (a::p.kept) ↔ BoxWord (a::w)
      rw [boxWord_cons,boxWord_cons]
      have he := ih p hp
      tauto

def boxRestrict (F : Coeff Letter) : Coeff Letter := by
  classical
  exact fun w=>if BoxWord w then F w else 0

theorem boxRestrict_at (F : Coeff Letter) (w : List Letter) (hw : BoxWord w) :
    boxRestrict F w=F w := by simp [boxRestrict,hw]

theorem boxRestrict_zero (F : Coeff Letter) (w : List Letter) (hw : ¬BoxWord w) :
    boxRestrict F w=0 := by simp [boxRestrict,hw]

@[simp] theorem boxRestrict_nil (F : Coeff Letter) : boxRestrict F []=F [] :=
  boxRestrict_at _ _ boxWord_nil

theorem boxRestrict_one : boxRestrict (oneCoeff : Coeff Letter)=oneCoeff := by
  funext w
  cases w with
  | nil => simp
  | cons a w => simp [boxRestrict,oneCoeff]

theorem boxRestrict_sub (F G : Coeff Letter) :
    boxRestrict (F-G)=boxRestrict F-boxRestrict G := by
  funext w
  by_cases h : BoxWord w <;> simp [boxRestrict,h]

theorem boxRestrict_conv (F G : Coeff Letter) :
    conv grade (boxRestrict F) (boxRestrict G)=boxRestrict (conv grade F G) := by
  funext w
  by_cases hw : BoxWord w
  · unfold conv correctedValue boxRestrict
    rw [if_pos hw]
    congr 1
    apply List.map_congr_left
    intro s hs
    obtain ⟨hr,hk⟩ := (boxWord_split w s hs).mpr hw
    simp [hr,hk]
  · rw [boxRestrict_zero _ _ hw]
    unfold conv correctedValue
    have hzero : ((splits grade w).map (fun s=>s.sign*boxRestrict F s.removed*boxRestrict G s.kept)) =
        (splits grade w).map (fun _=>(0:ℂ)) := by
      apply List.map_congr_left
      intro s hs
      have hbad := fun h=>hw ((boxWord_split w s hs).mp h)
      by_cases h : BoxWord s.removed
      · simp [boxRestrict,h,show ¬BoxWord s.kept from fun hk=>hbad ⟨h,hk⟩]
      · simp [boxRestrict,h]
    rw [hzero]
    simp

theorem boxRestrict_power (F : Coeff Letter) (n : ℕ) :
    power grade (boxRestrict F) n=boxRestrict (power grade F n) := by
  induction n with
  | zero => simpa only [power] using boxRestrict_one.symm
  | succ n ih => rw [power_succ,power_succ,ih,boxRestrict_conv]

theorem boxRestrict_exp (F : Coeff Letter) :
    actualExp grade (boxRestrict F)=boxRestrict (actualExp grade F) := by
  funext w
  simp only [actualExp,truncExp_apply,boxRestrict_power]
  by_cases hw : BoxWord w <;> simp [boxRestrict,hw,actualExp,truncExp_apply]

theorem boxRestrict_log (F : Coeff Letter) :
    actualLog grade (boxRestrict F)=boxRestrict (actualLog grade F) := by
  have he : aug (boxRestrict F)=boxRestrict (aug F) := by
    unfold aug
    rw [boxRestrict_sub,boxRestrict_one]
  funext w
  simp only [actualLog,truncLog_apply,he,boxRestrict_power]
  by_cases hw : BoxWord w <;> simp [boxRestrict,hw,actualLog,truncLog_apply,power_succ]

theorem boxRestrict_translated (F : Coeff Letter) (x : Coordinates) :
    translatedCoeff (boxRestrict F) x=boxRestrict (translatedCoeff F x) := by
  classical
  funext w
  unfold translatedCoeff pullback boxRestrict
  rw [if_congr (boxWord_translate _ _) rfl rfl]

end Step17Prep.CorrectedUniform
