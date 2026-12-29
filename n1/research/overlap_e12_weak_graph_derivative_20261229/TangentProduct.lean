import PathVariation

noncomputable section
namespace Overlap.WeakGraph
set_option maxHeartbeats 1000000

variable {A : Type*} [Ring A]

/-- Both entries are in the same matrix ring. The second is the tangent. -/
def join (u v : A × A) : A × A :=
  (u.1 * v.1, u.2 * v.1 + u.1 * v.2)

def reversal (u : A × A) (r : A) : A × A :=
  (r, -(r * u.2 * r))

def walk : List (A × A) → A × A
  | [] => (1,0)
  | u :: p => join u (walk p)

theorem join_assoc (u v w : A × A) : join (join u v) w = join u (join v w) := by
  simp only [join, mul_assoc, add_mul, mul_add, add_assoc]

theorem walk_append (p q : List (A × A)) :
    walk (p ++ q) = join (walk p) (walk q) := by
  induction p with
  | nil => simp [walk, join]
  | cons u p ih => simp only [List.cons_append, walk, ih, join_assoc]

theorem cancel_suffix (u : A × A) (r : A) (hr : u.1 * r = 1) :
    join u (reversal u r) = (1,0) := by
  simp only [join, reversal, hr, mul_neg, ← mul_assoc, one_mul, add_neg_cancel]

theorem cancel_prefix (u : A × A) (r : A) (hr : r * u.1 = 1) :
    join (reversal u r) u = (1,0) := by
  simp only [join, reversal, hr, neg_mul, mul_assoc, mul_one, neg_add_cancel]

/-- Split tangent expressed at the initial vertex of the whole path. -/
theorem split_left (u v : A × A) (r s : A) (hs : v.1 * s = 1) :
    (join u v).2 * (s*r) = u.2 * r + u.1 * (v.2 * s) * r := by
  simp only [join, add_mul, mul_assoc]
  rw [← mul_assoc v.1 s, hs, one_mul]

theorem split_right (u v : A × A) (r s : A) (hr : r * u.1 = 1) :
    (s*r) * (join u v).2 = s * (r * u.2) * v.1 + s * v.2 := by
  simp only [join, mul_add, mul_assoc]
  rw [← mul_assoc r u.1, hr, one_mul]

theorem link_left (u T : A) (r : A) (hr : u*r = 1) :
    (T*u) * r = T := by rw [mul_assoc, hr, mul_one]

theorem link_reversed (u T : A) (r : A) (hr : u*r = 1) :
    (reversal (u,T*u) r).2 = -(r*T) := by
  simp [reversal, mul_assoc, hr]

theorem double_reverse (u : A × A) (r : A) (h : r * u.1 = 1) (k : u.1 * r = 1) :
    reversal (reversal u r) u.1 = u := by
  simp only [reversal, mul_neg, neg_mul, neg_neg, ← mul_assoc, k, one_mul]
  rw [mul_assoc, h, mul_one]

#print axioms Overlap.WeakGraph.join
#print axioms Overlap.WeakGraph.reversal
#print axioms Overlap.WeakGraph.walk
#print axioms Overlap.WeakGraph.join_assoc
#print axioms Overlap.WeakGraph.walk_append
#print axioms Overlap.WeakGraph.cancel_suffix
#print axioms Overlap.WeakGraph.cancel_prefix
#print axioms Overlap.WeakGraph.split_left
#print axioms Overlap.WeakGraph.split_right
#print axioms Overlap.WeakGraph.link_left
#print axioms Overlap.WeakGraph.link_reversed
#print axioms Overlap.WeakGraph.double_reverse

end Overlap.WeakGraph
