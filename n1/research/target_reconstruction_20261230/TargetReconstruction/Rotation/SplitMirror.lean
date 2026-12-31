import TargetReconstruction.Rotation.SplitFrame
import TargetReconstruction.Rotation.SplitOrder

/-! Changing the axis of reflection of a projected word. -/
namespace TargetReconstruction.Rotation.Split
open Matrix Complex MeasureTheory Filter Paper Tail
open scoped Topology ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}


variable {Γ : Finset Lift} {k : ℕ} {x : Fin k → Space}

def tau (i j : Ix) : ℝ := (if j = i then -1 else 1) * (if j = 3 then -1 else 1)
def chi (ρ σ i : Ix) := tau i ρ * tau i σ

lemma tau_sign (i : Ix) : Signs (tau i) := by
  intro j; unfold tau; split_ifs <;> norm_num

lemma chi_sign (ρ σ : Ix) : Signs (chi ρ σ) := by
  intro i
  rcases tau_sign i ρ with a|a <;> rcases tau_sign i σ with b|b <;> simp [chi,a,b]

lemma chi_minus {ρ σ : Ix} (h : ρ ≠ σ) : ∃ i, chi ρ σ i = -1 := by
  by_cases e : ρ = 3 ∨ σ = 3
  · obtain ⟨i,hi⟩ : ∃ i : Ix, i ≠ ρ ∧ i ≠ σ := by
      fin_cases ρ <;> fin_cases σ <;> decide
    use i
    rcases e with rfl|rfl <;> simp [chi,tau,hi.1.symm,hi.2.symm,h,h.symm]
  · use ρ
    push Not at e
    simp [chi,tau,h.symm,e]

private lemma flip_apply (p : Space) (i : Ix) :
    flip p i = (if i = 3 then -1 else 1) * p i := by
  by_cases hi : i = 3 <;> simp [hi,flip] <;> ring

def spin (d : Frame) := d.g⁻¹ * adj d.g

lemma reflect (d : Frame) :
    Acts (spin d) (turn (tau (d.π 3))) := by
  apply Acts.div d.act d.act.adj
  intro p
  ext i
  change d.f _ i = flip (d.f _) i
  rw [flip_apply,Frame.apply,Frame.apply,flip_apply]
  simp [turn,tau]

def shiftQ (d : Frame) (q : Lift) : Lift :=
  (spin d * q.1, fun i => tau (d.π 3) i * q.2 i)

lemma shift_mem (d : Frame) (hg : IsSigns Γ) {q : Lift} (hq : q ∈ Γ) :
    shiftQ d q ∈ Γ := by
  obtain ⟨s,a,b,t⟩ := (hg q).mp hq
  have ac : Acts q.1 (turn q.2) := by
    refine ⟨a,b,fun p => ?_⟩
    rw [← t]
    congr 1
    ext i; exact (mulVec_diagonal _ _ _).symm
  have r := (reflect d).mul ac
  refine (hg _).mpr ⟨fun i => ?_,r.1,r.2.1,fun p => ?_⟩
  · rcases s i with e|e <;> rcases tau_sign (d.π 3) i with f|f <;> simp [shiftQ,e,f]
  · change _ = (spin d * q.1).1.val * quaternion p * (spin d * q.1).2.valᵀ
    rw [← r.2.2]
    congr 1
    ext i
    simp [shiftQ,mulVec_diagonal,turn,mul_assoc]

lemma shift_sum (d : Frame) (hg : IsSigns Γ) (F : Lift → ℂ) :
    ∑ q ∈ Γ, F q = ∑ q ∈ Γ, F (shiftQ d q) := by
  have inj : Function.Injective (shiftQ d) := by
    intro q u e
    refine Prod.ext (mul_left_cancel (show spin d * q.1 = spin d * u.1 from congrArg Prod.fst e)) ?_
    funext i
    have h := congrArg (fun z : Lift => z.2 i) e
    rcases tau_sign (d.π 3) i with a|a <;> simpa [shiftQ,a] using h
  have eq : Γ.image (shiftQ d) = Γ :=
    Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr fun q h => shift_mem d hg h)
      (Finset.card_image_of_injective _ inj).ge
  have t : ∑ q ∈ Γ.image (shiftQ d), F q = ∑ q ∈ Γ, F (shiftQ d q) := Finset.sum_image inj.injOn
  rw [eq] at t; exact t

def rot (o : Ops V) (d : Frame) (w : Dots V) :=
  w.map fun e => (o.rot d.g e.1,d.f e.2)

lemma rotate (ha : RightAngles o G) (d : Frame) (w : Dots V) (hw : Sep (rot o d w)) :
    dots G (rot o d w) = dots G w := by
  have e : Sep w := (List.pairwise_map.mp hw).imp fun h a => h (congrArg d.f a)
  rw [rot,dots_map]
  exact ha.rotation _ _ _ d.right _ _ e.inj (fun j => d.act.2.2 _) _

private def altered (o : Ops V) (d : Frame) (w : Dots V) :=
  (w.map fun e => (o.star (o.rot (adj d.g) e.1), d.f (flip e.2))).reverse

private lemma adjStar (ha : RightAngles o G) (d : Frame) (v : V) :
    IsNull G (o.star (o.rot (adj d.g) v) - o.rot d.g (o.star v)) := by
  have c (A : SL2) : IsConj (bar A) A := by
    change A.val = (A.val.map conj).map conj
    ext; simp
  exact ha.star_rot _ _ _ _ (c d.g.1) (c d.g.2) v

private lemma alter (ha : RightAngles o G) (d : Frame) (w l r : Dots V)
    (hs : Sep (l ++ (altered o d w ++ r))) :
    dots G (l ++ (altered o d w ++ r)) = dots G (l ++ (rot o d (mirrored o w) ++ r)) := by
  induction w using List.reverseRecOn generalizing l with
  | nil => rfl
  | append_singleton w e ih =>
    simp only [altered,mirrored,rot,List.map_append,List.map_nil,List.reverse_append,
      List.reverse_singleton,List.nil_append,List.map_cons,List.cons_append] at hs ⊢
    rw [replace _ _ _ (adjStar ha d e.1) hs]
    simpa [altered,rot,mirrored] using
      ih (l ++ [(o.rot d.g (o.star e.1),d.f (flip e.2))]) (sep_pos hs (by simp [altered]))

lemma rotatePair (ha : RightAngles o G) (d : Frame) (w v : Dots V) (a : Space)
    (hs : Sep (altered o d w ++ pushed (d.f a) (rot o d v))) :
    dots G (altered o d w ++ pushed (d.f a) (rot o d v)) =
    dots G (mirrored o w ++ pushed a v) := by
  have h := alter ha d w [] _ hs
  rw [List.nil_append,List.nil_append] at h
  have e : rot o d (mirrored o w ++ pushed a v) =
      rot o d (mirrored o w) ++ pushed (d.f a) (rot o d v) := by
    simp [rot,pushed,List.map_map,Function.comp_def,Frame.add]
  rw [h,← e]
  exact rotate ha d _ (sep_pos hs (by rw [e]; simp [altered,rot,mirrored,List.map_map,Function.comp_def]))

lemma mirror_signed (o : Ops V) (d : Frame) (q : Lift) (x : Fin k → Space) (u : Fin k → V) :
    mirrored o (rot o d (signed o (shiftQ d q) x u)) = altered o d (signed o q x u) := by
  have t (p : Space) : flip (d.f (turn (tau (d.π 3)) p)) = d.f (flip p) := by
    have a := (d.act.mul (reflect d)).2.2 p
    change quaternion (d.f _) = _ at a
    rw [spin, mul_inv_cancel_left] at a
    have b := Integration.quatInj (a.trans (d.act.adj.2.2 p).symm)
    rw [b,Cone.flip_flip]; rfl
  simp only [mirrored,rot,altered,signed,List.map_ofFn]
  congr 2
  funext j
  simp only [Function.comp_apply,shiftQ]
  apply Prod.ext
  · simp only [← Module.End.mul_apply, ← map_mul, spin, ← mul_assoc, mul_inv_cancel, one_mul]
  · convert t (turn q.2 (x j)) using 3
    ext i; simp [turn,mul_assoc]
    rfl

end
end TargetReconstruction.Rotation.Split
