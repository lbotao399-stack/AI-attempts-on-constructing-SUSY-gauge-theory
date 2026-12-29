import UniformWord

/-!
# Move a local vector into the last fixed position
-/
noncomputable section
open Filter GoT
open scoped Filter
namespace LocalCharge
variable {I : Type} {T : Theory} {f : Filter I} {p : ℝ} {R : ℕ → ℝ}

variable {κ : Type} [DecidableEq κ] {g : ℕ → Test} {s S : Finset κ} {j : κ}
  {σ : I → κ → ℕ} {w : List κ} {A G : κ → Family I T.U.smooth}
variable {F : κ → Module.End ℂ T.U.smooth}

def appendCore (w : List κ) : List (Option κ) := w.map some ++ [none]

def extra {E : Type} (A : E) (F : κ → E) (x : Option κ) : E :=
  x.elim A F

omit [DecidableEq κ] in
theorem core_nodup (h : w.Nodup) : (appendCore w).Nodup := by
  rw [appendCore, List.nodup_append]
  exact ⟨h.map (Option.some_injective κ), by simp, by simp [List.disjoint_iff_ne]⟩

theorem core_inj {s : κ → ℕ} (inj : Set.InjOn s (S : Set κ)) :
    Set.InjOn (extra 0 s) (↑(S.image some) : Set (Option κ)) := by
  intro x hx y hy eq
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
  exact congrArg some (inj ha hb eq)

theorem core_polys {D} (a : Polynomial T D)
    (hf : ∀ j ∈ w, j ∉ S → Polynomial T (F j)) :
    ∀ j ∈ appendCore w, j ∉ S.image some → Polynomial T (extra D F j) := by
  rintro (_|x) hx ho
  · exact a
  · exact hf x (by simpa [appendCore] using hx) (by simpa using ho)

theorem word_extra (w : List κ) (S : Finset κ) (L : Option κ → Module.End ℂ T.U.smooth)
    (F : κ → Module.End ℂ T.U.smooth) (D : Module.End ℂ T.U.smooth) :
    word (T := T) (S.image some) (appendCore w) L (extra D F) =
      word (T := T) S w (fun j => L (some j)) F * D := by
  simp [word,appendCore,extra,List.map_map,Function.comp_def]

#print axioms LocalCharge.appendCore
#print axioms LocalCharge.extra
#print axioms LocalCharge.core_nodup
#print axioms LocalCharge.core_inj
#print axioms LocalCharge.core_polys
#print axioms LocalCharge.word_extra
end LocalCharge
