import LocalRatios.Incidence

/-! The identity completion and affine source agree at the same site. Frozen terms are compared after adjoining the omitted zeros. -/
namespace XuGap.LocalRatios
noncomputable section
open scoped BigOperators

open OccupiedCover ActualNativeFaceSelectorBall851
open ActualFiniteSU2OverlapU01 (Link Config)
open PhysicalWindows (Coordinate possible activeSet held keep parents)
open ActualSelectedGramWindowBinding851 Sprint19
variable {n m r : ℕ} [NeZero m] {I J F : Type}
    {W : Sprint19.Windows I (Coordinate n)} {Z : Sprint19.Windows J (Coordinate n)}
    {X Y : Rows (Coordinate n) F} {read : F → Finset (Link n)}
    {a b : Coordinate n} {f : F}
    (π : Coordinate n → Site m)
variable [Fintype F] (p : possible X read) (q : possible Y read) (d : Width π r read)
    (e : Incident X Y read a) (active : ∀ b, near π r a b → (b ∈ W.active ↔ b ∈ Z.active))

include p q d e active in
theorem gram (b : Coordinate n) :
    fullSelectedGram W X a b = fullSelectedGram Z Y a b := by
  have hn : a ∉ W.active ↔ a ∉ Z.active := not_congr (active a (same π a r))
  rw [fullSelectedGram,fullSelectedGram]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun f _ => ?_) ?_
  case refine_2 => split_ifs <;> tauto
  by_cases h : a.1 ∈ read f
  · rw [entry π p q d e active h a,entry π p q d e active h b]
  rw [missing p h,missing q h,zero_mul,zero_mul]

include p q d e active in
theorem source :
    fullSelectedSource W X a = fullSelectedSource Z Y a := by
  refine Finset.sum_congr rfl fun f _ => ?_
  by_cases h : a.1 ∈ read f
  · rw [entry π p q d e active h a,(e f h).2]
  rw [missing p h,missing q h,zero_mul,zero_mul]

variable {M N : Finset (Link n)} {x y : Coordinate n → ℝ}

include p q d e in
omit [Fintype F] in
theorem frozen (h : ∀ b, near π r a b → (b.1 ∈ M ↔ b.1 ∈ N) ∧ x b = y b) :
    Incident (held M x X) (held N y Y) read a := by
  intro f hf
  refine ⟨(e f hf).1,?_⟩
  have lift (Z : Rows (Coordinate n) F) (S : Finset (Link n)) (u : Coordinate n → ℝ) :
      (held S u Z).f f = Z.f f +
        ∑ z : Coordinate n, if z.1 ∈ S then Z.L f z*u z else 0 := by
    rw [← Finset.sum_filter]
    have v : (Finset.univ.filter fun z : Coordinate n => z.1 ∈ S) = activeSet S := by
      ext; simp [activeSet]
    rw [v]; rfl
  rw [lift,lift,(e f hf).2]
  refine congrArg (Y.f f + ·) (Finset.sum_congr rfl fun z _ => ?_)
  by_cases hz : z.1 ∈ read f
  · obtain ⟨hm,hu⟩ := h z (d f a z hf hz)
    simp only [hm,hu,(e f hf).1]
  simp only [p _ _ hz,q _ _ hz,zero_mul,ite_self]

end
end XuGap.LocalRatios
#print axioms XuGap.LocalRatios.gram
#print axioms XuGap.LocalRatios.source
#print axioms XuGap.LocalRatios.frozen
