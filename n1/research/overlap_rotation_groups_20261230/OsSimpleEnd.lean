import OsColumnPath
import OsPerturb
import OsSLHomeo

/-!
# All paths with the same endpoints in SL(2,C) are homotopic relative to the endpoints
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection
open unitInterval
variable {x y : available}

theorem replace_lower (p : _root_.Path x y) (m : regularEntry p)
    (g : I → ℂ) (c : Continuous g) (o : g 0 = x.val.2.1) (i : g 1 = y.val.2.1) :
    ∃ q : _root_.Path x y, p.Homotopic q ∧ ∀ t, (q t).val.2.1 = g t := by
  let f := fun t => ((p t).val.1,g t,(p t).val.2.2)
  have a : Continuous (fun t => (p t).val) := continuous_subtype_val.comp p.continuous
  obtain ⟨q,b⟩ := parameter_path (x := x) (y := y) f (a.fst.prodMk (c.prodMk a.snd.snd))
    (by simp [f,o]) (by simp [f,i]) (fun t u v => Or.inl (m t u v))
  refine ⟨q,straight p q ?_,fun t => by rw [b]⟩
  intro s t u v
  rw [b]
  apply Or.inl
  change blend s (p t).val.1 (p t).val.1 ≠ 0
  rw [blend_self]
  exact m t u v

theorem homotopic_columns (p q : _root_.Path x y) : p.Homotopic q := by
  obtain ⟨p',rp,hp⟩ := perturb p
  obtain ⟨q',rq,hq⟩ := perturb q
  obtain ⟨g,c,o,i,e⟩ := bridge x.val.2.1 y.val.2.1
  obtain ⟨u,a,d⟩ := replace_lower p' rp g c o i
  obtain ⟨v,b,j⟩ := replace_lower q' rq g c o i
  have z : u.Homotopic v := by
    apply straight
    intro s t w k
    apply Or.inr
    change blend s (u t).val.2.1 (v t).val.2.1 ≠ 0
    rw [d,j,blend_self]
    exact e t w k
  exact (hp.trans a).trans (z.trans (hq.trans b).symm)

theorem sl_simple : SimpleClaim :=
  sl_transfer (simply_connected_iff_paths_homotopic'.mpr
    ⟨available_paths,fun p q => homotopic_columns p q⟩)

#print axioms OsReflection.replace_lower
#print axioms OsReflection.homotopic_columns
#print axioms OsReflection.sl_simple
end OsReflection
