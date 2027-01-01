import ChargeLimit.WhitneyAdjoint

/-! Split off the Laplacian kernel by finite-dimensional duality. The
argument on the range needs no volume-dependent inverse estimate. -/
noncomputable section
open Paper
namespace ChargeLimit.Whitney
variable {N : ℕ+} {i j k : Fin 4}

variable {b c : Bit} {x y : Lattice N}

variable {A B : Edges N} {a : Edges (N*2)} {F G : Faces N} {f g : Scalar N}

variable {Z : Faces (N*2)}

def operator (N : ℕ+) : Scalar N →ₗ[ℝ] Scalar N where
  toFun := lap
  map_add' := by
    intro f g
    have he (i : Fin 4) : back i (diff i (f+g)) =
        back i (diff i f) + back i (diff i g) := by
      funext x
      simp only [back,translate,diff,Pi.add_apply,Pi.sub_apply]
      ring
    simp only [lap,he,Finset.sum_add_distrib]
  map_smul' := by
    intro r f
    have he (i : Fin 4) : back i (diff i (r • f)) = r • back i (diff i f) := by
      funext x
      simp only [back,translate,diff,Pi.smul_apply,smul_eq_mul,Pi.sub_apply]
      ring
    simp only [lap,he,Finset.smul_sum,RingHom.id_apply]

lemma mass_zero (f : Scalar N) (h : mass f = 0) : f = 0 := by
  funext x
  have hs : (f x)^2 ≤ mass f := Finset.single_le_sum
    (f:=fun x => (f x)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ x)
  exact sq_eq_zero_iff.mp (le_antisymm (hs.trans_eq h) (sq_nonneg _))

lemma no_chain (h : lap (lap f) = 0) : lap f = 0 := by
  apply mass_zero
  rw [← dot_self,lap_self,h]
  simp [dot]

theorem split (f : Scalar N) : ∃ g : Scalar N, lap (f - lap g) = 0 := by
  let T := operator N
  let R := LinearMap.range T
  let S : R →ₗ[ℝ] R := T.rangeRestrict.comp R.subtype
  have hi : Function.Injective S := by
    intro a b hab
    have he : T (a.val - b.val) = 0 := by
      rw [map_sub,sub_eq_zero]
      exact congrArg Subtype.val hab
    obtain ⟨x,hx⟩ := LinearMap.mem_range.mp (R.sub_mem a.property b.property)
    rw [← hx] at he
    exact Subtype.ext (sub_eq_zero.mp (hx.symm.trans (no_chain (f:=x) he)))
  obtain ⟨b,hb⟩ := (LinearMap.injective_iff_surjective.mp hi) (T.rangeRestrict f)
  obtain ⟨g,hg⟩ := LinearMap.mem_range.mp b.property
  refine ⟨g,?_⟩
  change T (f - T g) = 0
  rw [map_sub,hg,sub_eq_zero]
  exact (congrArg Subtype.val hb).symm

end ChargeLimit.Whitney
