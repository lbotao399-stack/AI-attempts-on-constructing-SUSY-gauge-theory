import ChargeLimit.BoundaryPositivity

/-! Graded exchange can be tested on compact vacuum products
alone. Compact truncation preserves the spacelike condition. -/
noncomputable section
open Paper Filter
open scoped Topology
namespace ChargeLimit.Reconstruction
open Ordered Physical GNS Reflection
variable {D : Data} {m : Word → ℂ} {l r : Paper.Field} {f g : Test}

def phase (l r : Paper.Field) : ℂ :=
  open Classical in if l.fermionic ∧ r.fermionic then -1 else 1

def Spacelike (f g : Test) : Prop :=
  ∀ x ∈ tsupport f, ∀ y ∈ tsupport g, lorentzForm (x-y) (x-y) < 0

def Exchange (m : Word → ℂ) : Prop :=
  ∀ (u v : Word), CompactWord u → CompactWord v → ∀ (l r : Paper.Field) (f g : Test),
    HasCompactSupport (⇑f) → HasCompactSupport (⇑g) → Spacelike f g →
    m (u ++ (l,f)::(r,g)::v) = phase l r * m (u ++ (r,g)::(l,f)::v)

lemma cut_sub (n : ℕ) (f : Test) : tsupport (cut n f) ⊆ tsupport f := by
  apply closure_mono
  intro x hx he
  exact hx (by rw [cut_apply,he,mul_zero])

lemma Spacelike.cut_both (h : Spacelike f g) (n : ℕ) :
    Spacelike (cut n f) (cut n g) :=
  fun x hx y hy => h x (cut_sub _ _ hx) y (cut_sub _ _ hy)

lemma Exchange.schwartz (h : Exchange D.moment) (hd : Ordered.Regular D)
    (u v : Word) (l r : Paper.Field) (hs : Spacelike f g) :
    D.moment (u ++ (l,f)::(r,g)::v) =
      phase l r * D.moment (u ++ (r,g)::(l,f)::v) := by
  apply tendsto_nhds_unique_of_eventuallyEq (truncate_moments hd _)
    ((truncate_moments hd _).const_mul _)
  filter_upwards with n
  simp only [truncate,List.map_append,List.map_cons]
  have hc (a : Test) : HasCompactSupport (⇑(cut n a)) :=
    (isCompact_closedBall (0:X) _).of_isClosed_subset (isClosed_tsupport _) (cut_support n a)
  exact h (truncate n u) (truncate n v) (truncated_compact n u) (truncated_compact n v) l r (cut n f) (cut n g) (hc f) (hc g)
    (hs.cut_both n)

theorem Exchange.local_ (h : Exchange D.moment) (hd : Ordered.Regular D)
    (l r : Paper.Field) (f g : Test) (hs : Spacelike f g) (u v : Word) :
    entry D.moment u ((l,f)::(r,g)::v) =
      phase l r * entry D.moment u ((r,g)::(l,f)::v) := by
  suffices ∀ t : Word, entry D.moment u (t ++ (l,f)::(r,g)::v) =
      phase l r * entry D.moment u (t ++ (r,g)::(l,f)::v) from this []
  induction u with
  | nil => exact fun t => h.schwartz hd t v l r hs
  | cons e u ih =>
    rcases e with ⟨b,q⟩
    intro t
    simp only [entry,Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_left_comm (phase l r)]
    exact congrArg _ (ih ((j,mirror q)::t))

end ChargeLimit.Reconstruction
