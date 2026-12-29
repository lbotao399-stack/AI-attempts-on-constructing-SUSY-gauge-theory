import XuGap.Sprint02StationaryDelta

/-!
A direct construction of the joined kernel from the signed cross, the
two-slot mass and the open end. Positions of the first two maps are fine
displacements. Only the final open end changes lattice. Occurrence labels
may include a choice of the contracted leg and a separate contact.
-/

noncomputable section
namespace XuGap.Sprint02
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {L : ℕ}

namespace Kernel
variable (C H : Kernel L E)

def route (p : Digit L × C.V × H.V) : (Digit L × H.V) × (Digit L × C.V) :=
  ((p.1 + residue L (C.off (p.1, p.2.1)), p.2.2), (p.1, p.2.1))

theorem route_injective : Function.Injective (route C H) := by
  intro p q h
  have he := congrArg (fun z : (Digit L × H.V) × (Digit L × C.V) =>
    (z.2.1, z.2.2, z.1.2)) h
  exact he

/-- q maps the first displacement to the output frame. -/
def chain (q : Digit L → Site → Site) : Kernel L E where
  V := C.V × H.V
  off p := q p.1 (C.off (route C H p).2) + H.off (route C H p).1
  op p := (H.op (route C H p).1).comp (C.op (route C H p).2)
  absSum := by
    have hp := H.absSum.mul_of_nonneg C.absSum (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p =>
      (H.op (route C H p).1).opNorm_comp_le (C.op (route C H p).2))
      (hp.comp_injective (route_injective C H))

theorem chain_size (q : Digit L → Site → Site) :
    (chain C H q).size ≤ H.size * C.size := by
  have hp := H.absSum.mul_of_nonneg C.absSum (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  unfold size
  rw [H.absSum.tsum_mul_tsum C.absSum hp]
  exact Summable.tsum_le_tsum_of_inj (route C H) (route_injective C H)
    (fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (fun p => (H.op (route C H p).1).opNorm_comp_le (C.op (route C H p).2))
    (chain C H q).absSum hp

end Kernel

def joined (s : Section4 L) (C H U : Kernel L E) : Kernel L E :=
  (C.chain H (fun _ z => z)).chain U (carry s)

theorem joined_size (s : Section4 L) (C H U : Kernel L E) :
    (joined s C H U).size ≤ U.size * (H.size * C.size) := by
  exact (Kernel.chain_size _ _ _).trans (mul_le_mul_of_nonneg_left
    (Kernel.chain_size C H _) (tsum_nonneg fun _ => norm_nonneg _))

/-- Exact contraction order, including both changes of landing residue. -/
theorem joined_apply (s : Section4 L) (C H U : Kernel L E)
    (a : Digit L) (i : C.V) (k : H.V) (v : U.V) (d : E) :
    let z := C.off (a, i)
    let h := (a + residue L z, k)
    (joined s C H U).op (a, (i, k), v) d =
      U.op (a + residue L (z + H.off h), v) (H.op h (C.op (a, i) d)) := by
  rfl

theorem cross_read [CompleteSpace E] (s : Section4 L) (C H U : Kernel L E)
    (d : Site → E) (hd : Summable (fun r => ‖d r‖)) (ho : ∀ r, d (-r) = -d r) :
    HasSum (fun p : (Digit L × (C.V × H.V) × U.V) × Site =>
      let a := p.1.1 + residue L p.2
      let i := p.1.2.1.1
      let z := C.off (a, i)
      let h := (a + residue L z, p.1.2.1.2)
      U.op (a + residue L (z + H.off h), p.1.2.2) (H.op h (C.op (a, i) (d p.2)))) 0 := by
  have hs := (push s (discreteRow d hd) (joined s C H U)).absSum.of_norm.hasSum
  rw [← Row.total, push_zero _ _ _ (odd_total d hd ho)] at hs
  exact hs

end XuGap.Sprint02

#print axioms XuGap.Sprint02.Kernel.route_injective
#print axioms XuGap.Sprint02.Kernel.chain_size
#print axioms XuGap.Sprint02.joined_size
#print axioms XuGap.Sprint02.joined_apply
#print axioms XuGap.Sprint02.cross_read
