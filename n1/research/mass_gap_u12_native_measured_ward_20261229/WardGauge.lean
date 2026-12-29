import XuGap.WardFlow
import XuGap.WardSpin

/-!
# The varied gauge scalar and the two-source term

The quadratic insertion changes the differentiated ordinary row by
f b, even for a slot with no direct ordinary row. The new pair
therefore contains −k(f b, f') in operator order.
-/

noncomputable section
namespace XuGap.Measured.Frame

variable {R X E I : Type*} [CommRing R] [AddCommGroup X] [AddCommGroup E] [Module R E]
    (P : Frame R X E) (f r df dr w : I → X) (dn : I → I → R)

def cross (i j : I) : R := P.k (df i) (r j) - P.k (dr i) (f j)

theorem entry_cross (i j : I) (x : E) :
    P.entry df dr i (P.entry f r j x) =
      P.cross f r df dr i j • x - P.entry f r j (P.entry df dr i x) := by
  simp only [entry,cross,LinearMap.add_apply,LinearMap.neg_apply,map_add,map_neg]
  rw [P.cc (dr i) (r j),P.aa (df i + dr i) (f j + r j),
    P.ac (r j) (df i + dr i),P.ac (dr i) (f j + r j),
    P.add (r j) (df i),P.add (dr i) (f j),P.skew (r j) (df i),P.skew (r j) (dr i)]
  simp only [add_smul,sub_smul,neg_smul]
  abel

theorem add_left (u v y : X) : P.k (u + v) y = P.k u y + P.k v y := by
  rw [P.skew (u+v),P.add,P.skew y u,P.skew y v,neg_add,neg_neg,neg_neg]

/-- Product-rule derivative of the *fused* scalar pair. -/
def dotJoint (i j : I) : R :=
  P.k (dr i) (f j) + P.k (r i) (df j) + dn i j

/-- Operator order, i.e. negative of j on left Grassmann coefficients. -/
def gaugePair (i j : I) : R :=
  P.k (df i) (r j) - P.k (df j) (r i) + dn i j - P.k (w i) (f j)

theorem gauge_cancel (i j : I) :
    P.dotJoint f r df dr dn i j + P.cross f r df (fun k => dr k + w k) i j =
      P.gaugePair f r df w dn i j := by
  rw [dotJoint,cross,gaugePair,P.add_left,P.skew (r i) (df j)]
  abel

theorem gauge_skew (hn : ∀ i j, dn i j = -dn j i)
    (hw : ∀ i j, P.k (w i) (f j) = -P.k (w j) (f i)) (i j : I) :
    P.gaugePair f r df w dn i j = -P.gaugePair f r df w dn j i := by
  rw [gaugePair,gaugePair,hn i j,hw i j]
  abel

theorem add_entry [Module R X] (h : P.Linear) (i : I) :
    P.entry df (fun k => dr k + w k) i = P.entry df dr i + P.Z (w i) := by
  rw [entry,entry,Z,h.C_add,← add_assoc,h.A_add]
  abel

#print axioms XuGap.Measured.Frame.cross
#print axioms XuGap.Measured.Frame.entry_cross
#print axioms XuGap.Measured.Frame.add_left
#print axioms XuGap.Measured.Frame.dotJoint
#print axioms XuGap.Measured.Frame.gaugePair
#print axioms XuGap.Measured.Frame.gauge_cancel
#print axioms XuGap.Measured.Frame.gauge_skew
#print axioms XuGap.Measured.Frame.add_entry

end XuGap.Measured.Frame
