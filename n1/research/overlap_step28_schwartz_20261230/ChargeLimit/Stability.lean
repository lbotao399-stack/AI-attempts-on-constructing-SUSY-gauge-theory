import ChargeLimit.Forms

/-! Both radii in a double action stabilize at operator level. Uniformity
in the spectator vectors will follow even from pointwise Ward tests. -/
noncomputable section
open Paper Filter
namespace ChargeLimit.Physical
variable {T : QuantumTheory} {J K : Current T} {A B : Op T} {s : ℂ}

lemma δ_sub (C A B : Op T) (s : ℂ) : δ C (A-B) s = δ C A s - δ C B s := by
  simp only [δ,mul_sub,sub_mul,smul_sub]
  abel

lemma Fixed.add (h : Fixed J A s) (k : Fixed J B s) : Fixed J (A+B) s := by
  filter_upwards [h,k] with i hi ki
  filter_upwards [hi,ki] with j hj kj
  rw [δ_add,δ_add _ A,hj,kj]

lemma Fixed.sub (h : Fixed J A s) (k : Fixed J B s) : Fixed J (A-B) s := by
  filter_upwards [h,k] with i hi ki
  filter_upwards [hi,ki] with j hj kj
  rw [δ_sub,δ_sub _ A,hj,kj]

lemma Fixed.smul (h : Fixed J A s) (z : ℂ) : Fixed J (z • A) s := by
  filter_upwards [h] with i hi
  filter_upwards [hi] with j hj
  rw [δ_scale,δ_scale _ A,hj]

lemma fixed_odd (W : Kinematics T) (J : Current T) {F : Test → Op T}
    (h : OddForm T F) {f : Test} (hf : HasCompactSupport (⇑f)) :
    Fixed J (F f) (-1) := by
  induction h generalizing f with
  | zero => simp [Fixed]
  | field l hl =>
    simpa only [hl,sign,if_true] using fixed_field W J l f hf
  | add _ _ ih ik => exact (ih hf).add (ik hf)
  | smul z _ ih => exact (ih hf).smul z
  | conj _ ih =>
    apply ih
    change IsCompact (tsupport (mirror f))
    rwa [mirror_support]

lemma compact_standard (n : ℕ) : HasCompactSupport (⇑(standard n)) :=
  compactTest ((unitBump ℝ).hasCompactSupport_normed (μ:=MeasureTheory.volume))
    (unitBump Spatial).hasCompactSupport n

lemma Fixed.action (h : Fixed J A s) (W : Kinematics T) (K : Current T) (i : ℕ) :
    Fixed J (δ (K.J standard i) A s) (-s) := by
  have he : Fixed J (K.J standard i) (-1) :=
    fixed_odd W J (K.odd 3) (compact_standard i)
  have h₁ := he.mul h
  have h₂ := (h.mul he).smul s
  rw [neg_one_mul] at h₁
  rw [mul_neg_one] at h₂
  exact h₁.sub h₂

def StableAt (J : Current T) (A : Op T) (s : ℂ) (i : ℕ) : Prop :=
  ∀ᶠ j in atTop, δ (J.J standard i) A s = δ (J.J standard j) A s

/-- No interchange of two infinite limits is built into this fact.
The second radius threshold can depend on the first. -/
theorem fixed_twice (W : Kinematics T) (h : Fixed J A s) (g : Fixed K A s) :
    ∀ᶠ i in atTop, ∀ᶠ j in atTop,
      ∀ᶠ i' in atTop, ∀ᶠ j' in atTop,
        twice (J.J standard) (K.J standard) i j A s =
        twice (J.J standard) (K.J standard) i' j' A s := by
  filter_upwards [h,g] with i hi gi
  filter_upwards [h.action W K i,g.action W J i] with j hj gj
  filter_upwards [hi,gi] with i' hi' gi'
  filter_upwards [hj,gj] with j' hj' gj'
  unfold twice
  rw [hj',gj',hi',gi']

end ChargeLimit.Physical
