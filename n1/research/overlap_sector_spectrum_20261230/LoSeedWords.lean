import LoSeparate

/-!
# The small family of words tests every positive local orbit
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory LorentzReflect
namespace LorentzRaw
variable {T : Theory} {W : Type} {P : Words T W} {K : ℝ → T.H →L[ℂ] T.H}
variable {w v : W} {G : ℝ → T.H} {δ : ℝ}

theorem seed_test (m : Motions P) (f : Functional P K) (h : Small P v)
    (u : ∀ t : ℝ, |t| < δ → Positive P (P.turn t w) ∧ G t = P.val (P.turn t w)) :
    Test T G δ (P.val v) := by
  obtain ⟨i,r,p,V,d,e⟩ := h
  refine ⟨r,p,V,d,fun y j => (e _ j).2.2,?_⟩
  intro s hs t ht hst
  obtain ⟨j,a⟩ := u t ht
  obtain ⟨k,b⟩ := u (t+s) hst
  obtain ⟨l,c,_⟩ := e s hs
  have q : Positive P (P.turn s (P.turn t w)) := by rw [m.turn_add,add_comm];exact k
  rw [a,b,c,symmetry m f j i q l,m.turn_add,add_comm t s]

theorem all_tests (m : Motions P) (f : Functional P K) (h : Total P)
    (u : ∀ t : ℝ, |t| < δ → Positive P (P.turn t w) ∧ G t = P.val (P.turn t w)) :
    Reflects T G δ := by
  apply Dense.mono _ h
  apply Submodule.span_mono
  rintro _ ⟨v,i,rfl⟩
  exact seed_test m f i u

#print axioms LorentzRaw.seed_test
#print axioms LorentzRaw.all_tests
end LorentzRaw
