import OsColumn

/-!
# Straight-line homotopies of columns stay fixed at both endpoints
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection
open unitInterval
variable {x y : available}

def blend (s : I) (a b : ℂ) := a + (s : ℝ) • (b-a)

theorem blend_zero (a b) : blend 0 a b = a := by simp [blend]

theorem blend_one (a b) : blend 1 a b = b := by simp [blend]

theorem blend_self (s a) : blend s a a = a := by simp [blend]

theorem blend_continuous {X : Type} [TopologicalSpace X] {s : X → I} {a b : X → ℂ}
    (c : Continuous s) (p : Continuous a) (q : Continuous b) :
    Continuous (fun t => blend (s t) (a t) (b t)) :=
  p.add ((continuous_subtype_val.comp c).smul (q.sub p))

def tween (s : I) (a b : ℂ × ℂ × ℂ) : ℂ × ℂ × ℂ :=
  (blend s a.1 b.1,blend s a.2.1 b.2.1,blend s a.2.2 b.2.2)

theorem tween_self (s a) : tween s a a = a := by simp [tween,blend_self]

theorem tween_continuous {X : Type} [TopologicalSpace X] {s : X → I} {a b : X → ℂ × ℂ × ℂ}
    (c : Continuous s) (p : Continuous a) (q : Continuous b) :
    Continuous (fun t => tween (s t) (a t) (b t)) :=
  (blend_continuous c p.fst q.fst).prodMk
    ((blend_continuous c p.snd.fst q.snd.fst).prodMk (blend_continuous c p.snd.snd q.snd.snd))

theorem interior_extension (f : I → ℂ × ℂ × ℂ) (a : f 0 = x.val) (b : f 1 = y.val)
    (h : ∀ t, t ≠ 0 → t ≠ 1 → f t ∈ available) (t : I) : f t ∈ available := by
  by_cases z : t = 0
  · rw [z,a]
    exact x.property
  by_cases v : t = 1
  · rw [v,b]
    exact y.property
  exact h t z v

theorem parameter_path (f : I → ℂ × ℂ × ℂ) (c : Continuous f) (a : f 0 = x.val) (b : f 1 = y.val)
    (h : ∀ t, t ≠ 0 → t ≠ 1 → f t ∈ available) :
    ∃ p : _root_.Path x y, ∀ t, (p t).val = f t :=
  ⟨⟨⟨fun t => ⟨f t,interior_extension f a b h t⟩,c.subtype_mk _⟩,
    Subtype.ext a,Subtype.ext b⟩,fun _ => rfl⟩

theorem straight (p q : _root_.Path x y)
    (h : ∀ s t : I, t ≠ 0 → t ≠ 1 → tween s (p t).val (q t).val ∈ available) :
    p.Homotopic q := by
  have b (s : I) (t : I) : tween s (p t).val (q t).val ∈ available :=
    interior_extension (x := x) (y := y) (fun u => tween s (p u).val (q u).val)
      (by simp [tween_self]) (by simp [tween_self]) (h s) t
  have cp := continuous_subtype_val.comp p.continuous
  have cq := continuous_subtype_val.comp q.continuous
  refine ⟨{ toFun := fun u => ⟨_,b u.1 u.2⟩
            continuous_toFun := (tween_continuous continuous_fst
              (cp.comp continuous_snd) (cq.comp continuous_snd)).subtype_mk _
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · intro t
    exact Subtype.ext (show tween 0 (p t).val (q t).val = (p t).val from by simp [tween,blend_zero])
  · intro t
    exact Subtype.ext (show tween 1 (p t).val (q t).val = (q t).val from by simp [tween,blend_one])
  · intro s t a
    apply Subtype.ext
    change tween s (p t).val (q t).val = (p t).val
    rcases a with rfl|z
    · simp [tween_self]
    · change t = 1 at z
      simp [z,tween_self]

#print axioms OsReflection.blend
#print axioms OsReflection.blend_zero
#print axioms OsReflection.blend_one
#print axioms OsReflection.blend_self
#print axioms OsReflection.blend_continuous
#print axioms OsReflection.tween
#print axioms OsReflection.tween_self
#print axioms OsReflection.tween_continuous
#print axioms OsReflection.interior_extension
#print axioms OsReflection.parameter_path
#print axioms OsReflection.straight
end OsReflection
