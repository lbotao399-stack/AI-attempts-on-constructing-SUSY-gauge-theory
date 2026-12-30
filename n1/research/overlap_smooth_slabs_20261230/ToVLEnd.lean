import ToVLPair
import ToVLEntry
import ToVFEnd
import ToVKEnd
import FdLetterTest

/-! At each pair of reflected words all sufficiently thin probes read a
bilinear form, simultaneously for every label and every spatial test. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open GoT GoT.Theory OsReflection FieldReconstruction
namespace GapWords
variable {T : Theory} {L P : Type} {R : Alphabet L} {M : Motion R} {m : ℕ}
  {A : Chart T M P} {F : Frame A m} {h : List L → ℂ} {ψ : ℕ → SpaceTest →ₗ[ℂ] Test}

theorem exact_contact (z : ∀ x w, h (translate M x w) = h w)
    (a : GradedDensity F h) (q : Profiles ψ) (j v : Word R) :
    ∀ᶠ n in atTop, ∃ B : T.L →ₗ[ℂ] SpaceTest →ₗ[ℂ] ℂ, ∀ V g,
      wordProbes R h (encode F ψ) n V g j v = B V g := by
  obtain ⟨r,i,u,rfl,rfl⟩ := simultaneous_retreat
    (SlabTransfer.retreat_words M (later M) (fun _ _ => rfl)) j v
  let s := SlabTransfer.step r
  have hs : 0 < s := SlabTransfer.step_pos r
  obtain ⟨ρ,c,b⟩ := a (s+s) (add_pos hs hs) i u
  filter_upwards [uniform_band q s hs] with n hn
  let W := (Deriv.tr (time s)).toLinearMap.comp (ψ n)
  have k (g) : HasCompactSupport (W g) := OddLocal.compact_tr _ (q.1 n g) _
  obtain ⟨B,e⟩ := pairing ρ c W k hn
  refine ⟨internal R i.val • B,fun V g => ?_⟩
  apply recombine F V g B (internal R i.val)
    (fun t => FieldReconstruction.sandwich R h [A.letter (F.part V t) (ψ n g)]
      (later M s i) (later M s u))
  intro t
  rw [middle F z s hs i u,e]
  exact congrArg (internal R i.val * ·) (b (F.part V t) (W g) (k g) (hn g))

theorem contact_linear (z : ∀ x w, h (translate M x w) = h w)
    (a : GradedDensity F h) (q : Profiles ψ) : ContactLinear (wordProbes R h (encode F ψ)) := by
  intro V U g f d j i
  have e := exact_contact z a q j i
  refine ⟨eventual_contact ?_,eventual_contact ?_,eventual_contact ?_,eventual_contact ?_⟩
  all_goals
    filter_upwards [e] with n hn
    obtain ⟨B,k⟩ := hn
    simp only [k,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]

theorem source : SourceClaim := by
  intro T L P R M m A F h z a
  obtain ⟨ψ,q⟩ := profiles
  obtain ⟨t,b,c,d⟩ := frame F q
  exact ⟨ungrade a,bulk A h (ungrade a),ψ,q,t,b,c,d,contact_linear z a q⟩

#print axioms GapWords.exact_contact
#print axioms GapWords.contact_linear
#print axioms GapWords.source
end GapWords
