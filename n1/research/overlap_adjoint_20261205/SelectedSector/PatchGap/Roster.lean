import PatchGap.Affine

/-! The fine potential includes the direct plaquette and every retained transport target, even when its present coefficient is zero. -/
namespace XuGap.PatchGap
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 PhysicalWindows
open scoped Matrix.Norms.Operator
open NormedSpace
variable {n : ℕ}

open ActualNativeAdditiveAxialCurl851 ActualNativeLocalGapRow851
variable [NeZero n]

open Sprint19
variable {H : Type} {m : ℕ}

variable {P : Data H n m}

structure Reads (H : Type) (n m : ℕ) where
  square : H → Plaquette n → Finset (Link n)
  targets : H → Plaquette n → Finset (Plaquette n)
  bond : H → Link m → Finset (Link n)

variable (S : Reads H n m)

def fineReads (h : H) (p : Plaquette n) :=
  S.square h p ∪ (S.targets h p).biUnion (S.square h)

def reads : Parent H n m → Finset (Link n)
  | (h,.inl p) => fineReads S h p
  | (h,.inr e) => S.bond h e

def potential : Label H n m → Finset (Link n) := reads S ∘ parent

structure Supported (P : Data H n m) : Prop where
  fine : ∀ h p i z, z.1 ∉ S.square h p → P.d h p i z = 0
  target : ∀ h p i q j, q ∉ S.targets h p → P.ell h p i q j = 0
  noise : ∀ h b i z, z.1 ∉ S.bond h b → P.Q h b i z = 0

omit [NeZero n] in
theorem support (s : Supported S P) : PhysicalWindows.possible (rows P) (potential S) := by
  rintro ⟨h,⟨p,b,c⟩ | ⟨e,c⟩⟩ z hbad
  · change z.1 ∉ fineReads S h p at hbad
    have f : z.1 ∉ S.square h p := fun hz => hbad (Finset.mem_union_left _ hz)
    have q (f' : Plaquette n) (i : Fin 3) : P.ell h p c f' i * P.d h f' i z = 0 := by
      by_cases ht : f' ∈ S.targets h p
      · have e : z.1 ∉ S.square h f' := fun he =>
          hbad (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨f',ht,he⟩))
        rw [s.fine _ _ _ _ e,mul_zero]
      rw [s.target _ _ _ _ _ ht,zero_mul]
    simp only [rows,coeff,s.fine _ _ _ _ f,q,mul_zero,Finset.sum_const_zero,ite_self]
  change z.1 ∉ S.bond h e at hbad
  simp only [rows,coeff,s.noise _ _ _ _ hbad,mul_zero,neg_zero]

end
end XuGap.PatchGap
#print axioms XuGap.PatchGap.Reads
#print axioms XuGap.PatchGap.fineReads
#print axioms XuGap.PatchGap.reads
#print axioms XuGap.PatchGap.potential
#print axioms XuGap.PatchGap.Supported
#print axioms XuGap.PatchGap.support
