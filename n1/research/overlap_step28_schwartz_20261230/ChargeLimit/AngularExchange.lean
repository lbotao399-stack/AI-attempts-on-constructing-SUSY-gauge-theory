import ChargeLimit.LocalRotations
import ChargeLimit.AdjacentPositions
import ChargeLimit.SchemeChecks

/-! Real local commutativity, including arbitrary spectators, from
comparisons made solely at strict Euclidean times. -/
noncomputable section
open Paper
namespace ChargeLimit.Rotation
open Ordered Reconstruction Tubes Physical
variable {D : Data} {u v : Word} {f g : Test} {A : Spin}

lemma Angular.word_pair (h : Angular D) (hd : Envelope D) (hi : Isotropic D)
    (hu : CompactWord u) (hv : CompactWord v) (l r : Paper.Field)
    (hf : HasCompactSupport (⇑f)) (hg : HasCompactSupport (⇑g))
    (hA : SpatialSpin A) (hw : Fits A f g) :
    D.moment (u ++ (l,f)::(r,g)::v) = phase l r * D.moment (u ++ (r,g)::(l,f)::v) := by
  obtain ⟨k,w,i,j,hij,he,he',h1,h2⟩ := adjacent_positions u v (l,f) (r,g)
  have hc : CompactWord (List.ofFn w) := by
    rw [h1]
    intro e he
    rcases List.mem_append.mp he with h'|h'
    · exact hu _ h'
    rcases List.mem_cons.mp h' with rfl|h'
    · exact hf
    rcases List.mem_cons.mp h' with rfl|h'
    · exact hg
    exact hv _ h'
  have ht := h.rotated hd hi hij (f:=fun a => (w a).2)
    (fun a => hc (w a) (List.mem_ofFn.mpr ⟨a,rfl⟩)) hA
    (by rw [he,he']; exact hw) (fun a => (w a).1)
  change D.moment (List.ofFn w) = phase (w i).1 (w j).1 *
    D.moment (List.ofFn (w ∘ Equiv.swap i j)) at ht
  rwa [h1,h2,he,he'] at ht

lemma difference_form {H J : Test → ℂ} (h : IsForm H) (j : IsForm J) (a : ℂ) :
    IsForm (fun f => H f - a * J f) := by
  obtain ⟨L,rfl⟩ := h
  obtain ⟨M,rfl⟩ := j
  exact ⟨L-a • M,rfl⟩

theorem Angular.exchange (h : Angular D) (hd : Envelope D) (hi : Isotropic D) :
    Exchange D.moment := by
  intro u v hu hv l r f g hf hg hs
  let F := fun a b : Test => D.moment (u ++ (l,a)::(r,b)::v) -
    phase l r * D.moment (u ++ (r,b)::(l,a)::v)
  apply sub_eq_zero.mp
  refine local_pair hf hg hs F ?_ ?_ (fun A hA a b ha hb hw =>
    sub_eq_zero.mpr (h.word_pair hd hi hu hv l r ha hb hA hw))
  · simpa only [F,List.append_assoc,List.cons_append,List.nil_append] using
      difference_form (hd.regular.word_form l u ((r,g)::v))
        (hd.regular.word_form l (u ++ [(r,g)]) v) (phase l r)
  intro a
  simpa only [F,List.append_assoc,List.cons_append,List.nil_append] using
    difference_form (hd.regular.word_form r (u ++ [(l,a)]) v)
      (hd.regular.word_form r u ((l,a)::v)) (phase l r)

theorem Angular.rows (h : Angular D) (hd : Envelope D) (hi : Isotropic D) :
    RowChecks D.moment := ⟨h.lorentz hd hi,h.exchange hd hi⟩

end ChargeLimit.Rotation
