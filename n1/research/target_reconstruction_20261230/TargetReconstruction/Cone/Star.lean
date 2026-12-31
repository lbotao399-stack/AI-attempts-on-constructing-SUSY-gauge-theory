import TargetReconstruction.Cone.Words
import TargetReconstruction.FluxInputs.Nodes

namespace TargetReconstruction.Cone
open Matrix Complex MeasureTheory Filter Paper Function
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
noncomputable section
namespace Words
variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
    {k : ℕ} {x : Fin k → Space} {u : Fin k → V} {i j : Fin k}

open Flux (hit)
variable {d : Fin 4 → Module.End ℂ V} {D : Module.End ℂ V} {a b c : V}

def Same (G : Points V) (a b : V) : Prop := IsNull G (a - b)

theorem same_iff : Same G a b ↔ ∀ k (i : Fin k) (u : Fin k → V) x, Injective x →
    G k x (update u i a) = G k x (update u i b) := by
  simp only [Same,IsNull,MultilinearMap.map_update_sub,sub_eq_zero]

@[refl] theorem Same.refl (a : V) : Same G a a := same_iff.mpr fun _ _ _ _ _ => rfl

@[symm] theorem Same.symm (h : Same G a b) : Same G b a :=
  same_iff.mpr fun _ _ _ _ hx => (same_iff.mp h _ _ _ _ hx).symm

theorem Same.trans (h : Same G a b) (g : Same G b c) : Same G a c :=
  same_iff.mpr fun _ _ _ _ hx => (same_iff.mp h _ _ _ _ hx).trans (same_iff.mp g _ _ _ _ hx)

theorem Same.star (h : Same G a b) (E : RightAngles o G) : Same G (o.star a) (o.star b) := by
  simpa only [Same,map_sub] using E.null_star _ h

theorem Same.par (h : Same G a b) (E : RightAngles o G) : Same G (o.par a) (o.par b) := by
  simpa only [Same,Ops.par,map_sub] using E.null_rot (-1,-1) _ h

theorem Same.var (h : Same G a b) (L : VarLaws o G d D) : Same G (D a) (D b) := by
  simpa only [Same,map_sub] using L.null _ h

theorem Same.neg (h : Same G a b) : Same G (-a) (-b) := by
  apply same_iff.mpr
  intro k i u x hx
  rw [MultilinearMap.map_update_neg,MultilinearMap.map_update_neg,eqSlot h hx]

theorem oddEq (L : VarLaws o G d D) (v : V) : Same G (o.par (D v)) (-D (o.par v)) := by
  simpa [Same] using L.odd v

theorem adjHit (E : RightAngles o G) (L : VarLaws o G d D) (v : V) :
    Same G (o.par (o.adjointVariation D v)) (o.star (D (o.star v))) := by
  have a : Same G (o.star (o.par v)) (o.par (o.star v)) := starPar E _
  have b : Same G (o.star (o.par (D (o.par (o.star v))))) (o.par (o.star (D (o.par (o.star v))))) := starPar E _
  have h := (((a.var L).star E).par E).trans (b.symm.trans ((oddEq L _).star E))
  simpa only [Ops.adjointVariation,LinearMap.neg_apply,LinearMap.comp_apply,map_neg,twice,neg_neg] using h.neg

def total (o : Ops V) (G : Points V) (D : Module.End ℂ V) (x : Fin k → Space) (u : Fin k → V) :=
  ∑ i, G k x (hit o D i u)

theorem wardPack (o : Ops V) (G : Points V) (D : Module.End ℂ V) (u : Fin k → V) (x : Fin k → Space) :
    wardSum o G D (pack u x) = total o G D x u := by
  have e : ∀ n (e : n = k), total o G D (x ∘ Fin.cast e) (u ∘ Fin.cast e) = total o G D x u := by
    rintro _ rfl; rfl
  rw [← e _ (List.length_ofFn (f := fun i => (u i,x i)))]
  simp only [pack,wardSum,List.get_ofFn,total,comp_def]
  rfl

theorem totalStar (E : RightAngles o G) (L : VarLaws o G d D) (hx : Injective x) (u : Fin k → V) :
    total o G (o.adjointVariation D) x u = conj (total o G D (mirror flip x) (mirror o.star u)) := by
  unfold total
  rw [← Equiv.sum_comp (Fin.revPerm (n := k)) (fun i => G k (mirror flip x) (hit o D i (mirror o.star u))),
    map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← realG E (flipInj hx), ← parG E hx]
  have e : mirror flip (mirror flip x) = x := by ext n; simp [mirror]
  rw [e]
  apply eqG hx
  intro n
  simp only [Function.comp_apply,mirror,Fin.revPerm_apply,Fin.rev_rev,hit,Fin.rev_lt_rev,Fin.rev_inj]
  rcases lt_trichotomy n i with h|rfl|h
  · simp only [h,not_lt.mpr h.le,h.ne,if_true,if_false,twice]
    exact Same.symm (E.star_star _)
  · simp only [lt_self_iff_false,if_false,if_true]
    exact adjHit E L _
  · simp only [h,not_lt.mpr h.le,h.ne',if_true,if_false]
    exact Same.symm (Same.trans (starPar E _) (Same.par (E.star_star _) E))

end Words
open Words

/-- Reflection and parity turn the charge identity into its adjoint identity. -/
theorem starNode : StarNode := by
  intro V _ _ o G d D E _ L w hw
  have h (k : ℕ) (u : Fin k → V) (x : Fin k → Space) (hx : Injective x) :
      wardSum o G D (refl o (pack u x)) = 0 → wardSum o G (o.adjointVariation D) (pack u x) = 0 := by
    rw [reflPack,wardPack,wardPack,totalStar E L hx]
    intro e
    rw [e,map_zero]
  simpa only [unpack] using h _ (fun i => (w.get i).1) _ (inj w hw)

end
end TargetReconstruction.Cone
