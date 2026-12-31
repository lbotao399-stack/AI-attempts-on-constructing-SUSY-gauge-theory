import SectorGap.VacGrowth
import SectorGap.VacFar
import GoT.Lib.Labels

/-!
# Growth on translates of a fixed word

Each letter has a formal adjoint on the smooth core. When the
translated supports avoid the denominator by spacelike separation,
the estimates only require ordinary local commutation on that core.
-/

noncomputable section
namespace SectorGap.Exterior
open Set GoT XuGap Defect
open scoped InnerProductSpace

variable {T : Theory} (h : SYM T)

def offset (T : Theory) (a : E4) (v : T.U.smooth) : T.U.smooth :=
  ⟨T.U.trans a v, PoincareRep.trans_mem v.2 a⟩

def word (T : Theory) (l : List (T.L × Test)) : T.U.smooth :=
  (l.map fun p => T.field p.1 p.2).prod T.Ω

def Outside (V : Set Momentum) (D : Module.End ℂ T.U.smooth) : Prop :=
  ∀ W : T.L, ∀ g : Test, HasCompactSupport ⇑g → apart (tsupport g) V →
    Commute D (T.field W g)

include h in
theorem grow {D : Module.End ℂ T.U.smooth} (d : Denominator D) (g : Sparse D T.Ω)
    {V : Set Momentum} (c : Outside (T := T) V D)
    (a : E4) (l : List (T.L × Test)) (hl : ∀ p ∈ l, HasCompactSupport ⇑p.2)
    (far : ∀ p ∈ l, apart (translated a (tsupport p.2)) V) :
    Sparse D (offset T a (word T l)) := by
  induction l with
  | nil =>
    have e : offset T a T.Ω = T.Ω := Subtype.ext (h.vacuum_trans _)
    simpa only [word,List.map_nil,List.prod_nil,Module.End.one_apply,e] using
      (show Sparse D T.Ω from g)
  | cons p l ih =>
    obtain ⟨u,hu,sub,shift⟩ := translated_test a p.2 (hl p List.mem_cons_self)
    have eq : offset T a (word T (p::l)) = T.field p.1 u (offset T a (word T l)) := by
      apply Subtype.ext
      exact h.field_trans p.1 a p.2 u shift (word T l)
    rw [eq]
    have b := ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))
      (fun q hq => far q (List.mem_cons_of_mem _ hq))
    exact b.carry d (c p.1 u hu (fun y hy => far p List.mem_cons_self y (sub hy)))
      (Z := T.field (T.star p.1) (GoT.cj u))
      (fun y v => h.field_star p.1 u _ (GoT.cj_apply u) v y)

#print axioms SectorGap.Exterior.grow
end SectorGap.Exterior
