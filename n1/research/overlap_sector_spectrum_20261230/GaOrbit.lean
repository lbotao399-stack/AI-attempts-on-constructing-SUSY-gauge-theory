import GaTotal

/-!
# Translations and the projection on all fixed vectors commute with the symmetry
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace SectorSymmetry
variable {T : Theory}

variable {M : Submodule ℂ T.L} {γ : T.L → T.L} {G : T.H ≃ₗᵢ[ℂ] T.H}

def shift (T : Theory) (x : E4) (l : List (T.L × Test)) : List (T.L × Test) :=
  l.map fun p => (p.1,Deriv.tr x p.2)

theorem shift_allowed (x : E4) {l} (k : Allowed T M l) : Allowed T M (shift T x l) := by
  intro p e
  obtain ⟨a,m,rfl⟩ := List.mem_map.mp e
  exact ⟨(k a m).1,OddLocal.compact_tr _ (k a m).2 x⟩

theorem shift_result (s : Seed T) (x : E4) (l : List (T.L × Test)) :
    T.U.trans x (result T l) = result T (shift T x l) := by
  have k := transport_word s x l T.Ω
  rw [show T.U.move x T.Ω = T.Ω from Subtype.ext (s.vacuum_trans x)] at k
  have e : word T (shift T x l) = translateWord T l x := by
    rw [word,shift,List.map_map]
    rfl
  unfold result
  rw [e]
  exact congrArg Subtype.val k

theorem translation (s : Seed T) (h : Total T M) (m : Implements T M γ G)
    (x : E4) (v : T.H) : G (T.U.trans x v) = T.U.trans x (G v) := by
  let U := G.toContinuousLinearEquiv.toContinuousLinearMap
  let A := (T.U.trans x).toContinuousLinearEquiv.toContinuousLinearMap
  have e : U.comp A = A.comp U := by
    apply agree_on_words h
    intro l c
    change G (T.U.trans x (result T l)) = T.U.trans x (G (result T l))
    rw [shift_result s,m _ (shift_allowed x c),m _ c,shift_result s]
    simp only [changeLabels,shift,List.map_map,Function.comp_def]
  exact DFunLike.congr_fun e v

theorem vacuum_fixed (m : Implements T M γ G) : G (T.Ω : T.H) = T.Ω :=
  m [] (fun _ h => by simp at h)

theorem stable (s : Seed T) (h : Total T M) (m : Implements T M γ G)
    {v : T.H} : Fixed T (G v) ↔ Fixed T v := by
  constructor
  · intro k x
    apply G.injective
    rw [translation s h m,k]
  · intro k x
    rw [← translation s h m,k]

theorem project_eq (s : Seed T) (h : Total T M) (m : Implements T M γ G)
    {E : T.H → T.U.smooth} (p : Projection T E) (v : T.H) : G (E v) = (E (G v) : T.H) := by
  refine fixed_eq ((stable s h m).mpr (p v).1) (p _).1 ?_
  intro w k
  obtain ⟨u,rfl⟩ := G.surjective w
  rw [(p _).2 _ k,G.inner_map_map,G.inner_map_map,(p _).2 u ((stable s h m).mp k)]

#print axioms SectorSymmetry.shift
#print axioms SectorSymmetry.shift_allowed
#print axioms SectorSymmetry.shift_result
#print axioms SectorSymmetry.translation
#print axioms SectorSymmetry.vacuum_fixed
#print axioms SectorSymmetry.stable
#print axioms SectorSymmetry.project_eq
end SectorSymmetry
