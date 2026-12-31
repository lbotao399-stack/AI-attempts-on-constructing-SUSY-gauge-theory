import TargetReconstruction.Current.TensorFlux

/-!
# The variation of a turned label
-/

namespace TargetReconstruction.Current.Tensor
open Matrix Complex Paper Cone Cone.Turn Rotation.Split
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 400000

open Words Variation Filter Function
variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {o' : Ops (Field → ℂ)}
    {j : (Field → ℂ) →ₗ[ℂ] V} {G : Points V} {d : Fin 4 → Module.End ℂ V}
    {δ : Fin 2 → Module.End ℂ V} {z y : ℂ}

variable (F : Basis)

/-- The small-box limit transports a single variation inside a correlation. -/
lemma transferSlot (E : RightAngles o G) (t : TargetLabels o o' j)
    (f : ∀ α, Flows o G d (J j z y α) (δ α))
    {k : ℕ} {x : Fin k → Space} (hx : Injective x) (u : Fin k → V) (i : Fin k) (α : Fin 2) :
    G k x (Flux.hit o (δ α) i u) =
      ∑ β, (F.g.1⁻¹).val α β *
        G k (F.f ∘ x) (Flux.hit o (δ β) i (o.rot F.g ∘ u)) := by
  have hy := F.inj.comp hx
  have lim := tendsto_finsetSum Finset.univ fun β _ =>
    ((f β).flux k (o.rot F.g ∘ u) (F.f ∘ x) hy i).const_mul ((F.g.1⁻¹).val α β)
  refine tendsto_nhds_unique ((f α).flux k u x hx i) (lim.congr' ?_)
  filter_upwards [transport F E t hx u z y α (x i),
    linearBox E hy (o.rot F.g ∘ u) (F.f (x i)) (J j z y) ((F.g.1⁻¹).val α)] with r hr hs
  exact hs.symm.trans hr

lemma parity (o : Ops V) (g : Spin) (v : V) :
    o.rot g (o.par v) = o.par (o.rot g v) := by
  change (o.rot g * o.rot (-1,-1)) v = (o.rot (-1,-1) * o.rot g) v
  rw [← map_mul,← map_mul]
  have e : g * (-1,-1) = (-1,-1) * g := by ext <;> simp
  rw [e]

/-- Undo the rotation and the parity prefix on the spectators to test arbitrary slots. -/
lemma variation (E : RightAngles o G) (t : TargetLabels o o' j)
    (f : ∀ α, Flows o G d (J j z y α) (δ α)) (α : Fin 2) (v : V) :
    Same G (o.rot F.g (δ α v))
      (∑ β, (F.g.1⁻¹).val α β • δ β (o.rot F.g v)) := by
  apply same_iff.mpr
  intro k i w q hq
  choose x hx using fun n => onto F (q n)
  have eq : F.f ∘ x = q := funext hx
  have hinj : Injective x := by
    intro a b h
    apply hq
    rw [← hx a,← hx b,h]
  let u := update (fun n => o.rot F.g⁻¹ (if n < i then o.par (w n) else w n)) i v
  have inv (a : V) : o.rot F.g (o.rot F.g⁻¹ a) = a := by
    change (o.rot F.g * o.rot F.g⁻¹) a = a
    rw [← map_mul,mul_inv_cancel,map_one]
    rfl
  have slot (D : Module.End ℂ V) : Flux.hit o D i (o.rot F.g ∘ u) =
      update w i (D (o.rot F.g v)) := by
    funext n
    by_cases h : n = i
    · subst n; simp [Flux.hit,u]
    by_cases hl : n < i <;> simp [Flux.hit,u,h,hl,inv,twice]
  have first : (fun n => o.rot F.g (Flux.hit o (δ α) i u n)) =
      update w i (o.rot F.g (δ α v)) := by
    funext n
    by_cases h : n = i
    · subst n; simp [Flux.hit,u]
    by_cases hl : n < i <;> simp [Flux.hit,u,h,hl,parity,twice,inv]
  have a := transferSlot F E t f hinj u i α
  rw [← E.rotation k _ _ F.right x (F.f ∘ x) hinj (fun _ => F.act.2.2 _),first,eq] at a
  simp only [slot] at a
  simpa only [MultilinearMap.map_update_sum,MultilinearMap.map_update_smul,smul_eq_mul] using a

lemma sumSame {a b : Fin 2 → V} (h : ∀ i, Same G (a i) (b i)) :
    Same G (∑ i, a i) (∑ i, b i) := by
  apply same_iff.mpr
  intro k i u x hx
  rw [MultilinearMap.map_update_sum,MultilinearMap.map_update_sum]
  exact Finset.sum_congr rfl fun n _ => eqSlot (h n) hx _ _

lemma reverseBar (A : SL2) : IsConj (bar A) A := by
  change A.val = (A.val.map conj).map conj
  ext i j
  simp

lemma starRot (E : RightAngles o G) (v : V) :
    Same G (o.rot F.g (o.star v)) (o.star (o.rot (reflected F).g v)) :=
  Same.symm (E.star_rot _ _ _ _ (reverseBar F.g.1) (reverseBar F.g.2) v)

lemma barInv (A : SL2) (a b : Fin 2) :
    conj (((bar A)⁻¹).val a b) = (A⁻¹).val a b := by
  unfold bar
  rw [← map_inv]
  exact starRingEnd_self_apply _

/-- Conjugating the reflected variation gives the inverse of the second spin factor. -/
lemma adjVariation (E : RightAngles o G) (t : TargetLabels o o' j) (hd : Derives G d)
    (f : ∀ α, Flows o G d (J j z y α) (δ α)) (α : Fin 2) (v : V) :
    Same G (o.rot F.g (o.adjointVariation (δ α) v))
      (∑ β, (F.g.2⁻¹).val α β • o.adjointVariation (δ β) (o.rot F.g v)) := by
  have s : Same G (o.rot (reflected F).g (o.star (o.par v)))
      (o.star (o.par (o.rot F.g v))) := by
    rw [← parity]
    exact Same.symm (E.star_rot _ _ _ _ (show IsConj F.g.2 (bar F.g.2) from rfl)
      (show IsConj F.g.1 (bar F.g.1) from rfl) _)
  have a := variation (reflected F) E t f α (o.star (o.par v))
  have b := a.trans (sumSame fun β => scale (s.var (varNode V o G d _ _ E hd (f β)).1) _)
  have c := (starRot F E _).trans (b.star E)
  simp only [map_sum,map_smulₛₗ,reflected,Rotation.Split.adj,barInv] at c
  simpa only [Ops.adjointVariation,LinearMap.neg_apply,LinearMap.comp_apply,
    map_neg,smul_neg,Finset.sum_neg_distrib] using c.neg

end
end TargetReconstruction.Current.Tensor
