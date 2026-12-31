import Guarded.Profiles

/-! A site tensor has one record of all argument and test reads. Failure of the remoteness test keeps a raw term and an actual incident obstruction. -/
namespace XuGap.Guarded
noncomputable section
open scoped BigOperators

variable {T J Seed Ω : Type}
    (blocked : Seed → Finset T)

structure Record (T J : Type) where
  guards : List J
  query : Finset T

variable (g : Record T J)

def remote : Prop := ∀ s, Disjoint g.query (blocked s)

theorem incident (bad : ¬ remote blocked g) :
    ∃ s : Seed, ∃ z ∈ g.query, z ∈ blocked s := by
  obtain ⟨s,h⟩ := not_forall.mp bad
  exact ⟨s,Finset.not_disjoint_iff.mp h⟩

abbrev branches := Option (Option (Fin g.guards.length))

variable (inner rare : J → Ω → ℝ) (x : Ω)

def profile := ∏ i, inner (g.guards.get i) x

def telescopeAt := share (fun i => rare (g.guards.get i) x)

open Classical in
def branch (b : branches g) : ℝ :=
  if remote blocked g then
    match b with
    | none => 0
    | some none => profile g inner x
    | some (some i) => (1-profile g inner x) * telescopeAt g rare x i
  else
    match b with
    | none => 1
    | some _ => 0

def representative (b : branches g) : Option J :=
  match b with
  | some (some i) => some (g.guards.get i)
  | _ => none

theorem failed (nz : branch blocked g inner rare x none ≠ 0) :
    ∃ s : Seed, ∃ z ∈ g.query, z ∈ blocked s := by
  refine incident blocked g fun h => nz ?_
  simp [branch,h]

theorem eligible (b : Option (Fin g.guards.length))
    (nz : branch blocked g inner rare x (some b) ≠ 0) : remote blocked g := by
  by_contra h
  exact nz (by simp [branch,h])

end
end XuGap.Guarded
#print axioms XuGap.Guarded.Record
#print axioms XuGap.Guarded.remote
#print axioms XuGap.Guarded.incident
#print axioms XuGap.Guarded.branches
#print axioms XuGap.Guarded.profile
#print axioms XuGap.Guarded.telescopeAt
#print axioms XuGap.Guarded.branch
#print axioms XuGap.Guarded.representative
#print axioms XuGap.Guarded.failed
#print axioms XuGap.Guarded.eligible
