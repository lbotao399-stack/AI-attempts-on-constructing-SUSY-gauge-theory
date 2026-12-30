import EbCTerm
import EbCSum
import EbYEnd

/-! Single-word slab moments and scalar coefficient limits suffice for
the polynomial two-sided energy bound on all finite combinations. -/
noncomputable section
open Filter Topology Set
open scoped SchwartzMap ComplexConjugate NNReal InnerProductSpace
open GoT GoT.Theory FieldReconstruction InsertionEstimate ChiralValues WordEstimate OsReflection
open WordShift SlabTransfer
namespace SlabCoefficients

theorem limit : LimitClaim := by
  intro T B I C E G A L g k a x y
  obtain ⟨m,z,d,v,c,h,u⟩ := a
  let M : ℕ → I → I → ℂ := fun n j i => ∑ r, value G C (z n r) j i
  have p := limit_form (M := M) u x y
  have q := (h.mul_const (size E x)).mul_const (size E y)
  refine le_of_tendsto_of_tendsto' p.norm q (fun n => ?_)
  unfold M
  rw [sum_form (fun i => value G C (z n i))]
  exact packet_bound g k (z n) (v n) (c n) x y

theorem from_slabs {T : Theory} (B : T.U.BorelCalculus) {I : Type} (C : ℝ≥0 → I → I)
    (E : I → T.U.smooth) (G : I → I → ℂ) (K : Kernel T I)
    (g : ShiftedWords B C E) (k : Gram E G) (a : FromSlabs G C K) : Thermal C E K := by
  intro V
  obtain ⟨N,D,s,d,p⟩ := a V
  refine ⟨N,D,s,d,fun f n x y => ?_⟩
  rw [← shift_form]
  exact limit B C E G _ _ g k (p f n) x y

theorem bound : BoundClaim := by
  intro T B I C E G K s g k r a
  exact thermal B C E K s g r (from_slabs B C E G K g k a)

#print axioms SlabCoefficients.limit
#print axioms SlabCoefficients.from_slabs
#print axioms SlabCoefficients.bound
end SlabCoefficients
