import PairSquares

/-! Insert independent nonnegative fugacities at the physical chiral pairs.
All statements hold at a single fixed gauge field. -/
namespace Paper.Occupied
open Matrix Function
open scoped ComplexOrder
noncomputable section
variable {N : ℕ+} (cut : Lattice N) (U : GaugeField N)

def chiralSource (s : (Lattice N × Bool) × Fin 3 → ℝ) : FieldOp N :=
  pairedSource (pairs N) (fun i => (s ((i.1,i.2.2),i.2.1) : ℂ))

def chiralPair (s : (Lattice N × Bool) × Fin 3 → ℝ)
    (v : List ((Lattice N × Bool) × Fin 3)) (X : Grassmann N) : ℂ :=
  fiber cut U (gaussianOn (chiralSource s) * ((v.map colourPair).prod * X)) / sigmaConstant N

def chiralMass (s : (Lattice N × Bool) × Fin 3 → ℝ)
    (v : List ((Lattice N × Bool) × Fin 3)) : ℝ :=
  (chiralPair cut U s v 1).re

variable (s : (Lattice N × Bool) × Fin 3 → ℝ)
    (v : List ((Lattice N × Bool) × Fin 3))

theorem chiralPair_zero (X : Grassmann N) :
    chiralPair cut U 0 v X = fiber cut U ((v.map colourPair).prod * X) / sigmaConstant N := by
  have hz : chiralSource (N:=N) 0 = 0 := by
    ext i j
    simp [chiralSource,pairedSource]
  have hg : gaussianOn (0 : FieldOp N) = 1 := by
    simp [gaussianOn,form,Finset.sum_range_succ',pow_succ]
  rw [chiralPair,hz,hg,one_mul]

theorem chiralPair_update (p : (Lattice N × Bool) × Fin 3) (t : ℝ) (X : Grassmann N) :
    chiralPair cut U (update s p t) v X =
      chiralPair cut U (update s p 0) v X + (t:ℂ) * chiralPair cut U (update s p 0) (p::v) X := by
  let s' := fun i : Lattice N × Fin 3 × Bool => (s ((i.1,i.2.2),i.2.1) : ℂ)
  let i := (p.1.1,p.2,p.1.2)
  have he (z : ℝ) : chiralSource (update s p z) = pairedSource (pairs N) (update s' i (z:ℂ)) := by
    unfold chiralSource
    congr 1
    funext q
    by_cases h : q = i
    · subst q
      rw [update_self]
      rw [update_self]
    · have h' : ((q.1,q.2.2),q.2.1) ≠ p := by
        intro h'
        apply h
        unfold i
        rw [← h']
      rw [update_of_ne h,update_of_ne h']
  have hp : gen (pairs N (i,false)) * gen (pairs N (i,true)) = colourPair p := by
    unfold i
    obtain ⟨⟨x,b⟩,a⟩ := p
    cases b <;> rfl
  unfold chiralPair
  rw [he,he,Complex.ofReal_zero,pairedSource_gaussian,hp,List.map_cons,List.prod_cons,
    mul_assoc,add_mul,one_mul,mul_add,smul_mul_assoc,mul_smul_comm,map_add,map_smul,
    smul_eq_mul,add_div,mul_div_assoc]
  simp only [mul_assoc]

theorem chiralMass_update (p : (Lattice N × Bool) × Fin 3) (t : ℝ) :
    chiralMass cut U (update s p t) v =
      chiralMass cut U (update s p 0) v + t * chiralMass cut U (update s p 0) (p::v) := by
  unfold chiralMass
  rw [chiralPair_update,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

theorem chiralMass_cons (p : (Lattice N × Bool) × Fin 3) :
    chiralMass cut U s v =
      chiralMass cut U (update s p 0) v + s p * chiralMass cut U s (p::v) := by
  have h := chiralMass_update cut U s v p (s p)
  have k := chiralMass_update cut U s (p::v) p (s p)
  have hz : chiralMass cut U (update s p 0) (p::p::v) = 0 := by
    simp [chiralMass,chiralPair,← mul_assoc,colourPair_square]
  rw [update_eq_self,hz,mul_zero,add_zero] at k
  rw [update_eq_self,← k] at h
  exact h

theorem chiral_source_induction {ι : Type} [DecidableEq ι] [Fintype ι]
    (P : (ι → ℝ) → Prop) (hz : P 0)
    (h : ∀ s : ι → ℝ, ∀ i, ∀ t : ℝ, 0 ≤ t → P (update s i 0) → P (update s i t))
    (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) : P x := by
  have aux (a : Finset ι) : ∀ y : ι → ℝ, (∀ i, 0 ≤ y i) → (∀ i, i ∉ a → y i = 0) → P y := by
    induction a using Finset.induction_on with
    | empty =>
      intro y _ hy
      rw [show y = 0 from funext fun i => hy i (Finset.notMem_empty _)]
      exact hz
    | @insert i a _ ih =>
      intro y hy hya
      rw [← update_eq_self i y]
      apply h _ _ _ (hy i)
      apply ih
      · intro j
        by_cases hj : j = i
        · subst j; simp
        · rw [update_of_ne hj]; exact hy j
      · intro j hj
        by_cases hji : j = i
        · subst j; simp
        · rw [update_of_ne hji]
          exact hya j (by simp [hji,hj])
  exact aux Finset.univ x hx (by simp)

theorem chiralPair_nonneg (hu : Regular U) (hs : ∀ i, 0 ≤ s i) :
    0 ≤ chiralPair cut U s v 1 := by
  refine chiral_source_induction (fun y => ∀ w, 0 ≤ chiralPair cut U y w 1) ?_ ?_ s hs v
  · intro w
    rw [chiralPair_zero,mul_one]
    exact colour_product_nonneg cut U hu w
  · intro y p t ht ih w
    rw [chiralPair_update]
    exact add_nonneg (ih w) (mul_nonneg (Complex.zero_le_real.mpr ht) (ih _))

theorem chiralMass_cast (hu : Regular U) (hs : ∀ i, 0 ≤ s i) :
    (chiralMass cut U s v : ℂ) = chiralPair cut U s v 1 := by
  exact Complex.ext rfl (Complex.nonneg_iff.mp (chiralPair_nonneg cut U s v hu hs)).2

theorem chiralMass_nonneg (hu : Regular U) (hs : ∀ i, 0 ≤ s i) :
    0 ≤ chiralMass cut U s v :=
  (Complex.nonneg_iff.mp (chiralPair_nonneg cut U s v hu hs)).1

theorem chiralMass_repeat (h : ¬ v.Nodup) : chiralMass cut U s v = 0 := by
  rw [chiralMass,chiralPair,repeated_pair_zero colourPair (fun _ q => colourPair_commute q _)
    colourPair_square v h,zero_mul,mul_zero,map_zero,zero_div,Complex.zero_re]

theorem chiralMass_move (p : (Lattice N × Bool) × Fin 3)
    (w : List ((Lattice N × Bool) × Fin 3)) :
    chiralMass cut U s (w ++ p :: v) = chiralMass cut U s (p :: (w ++ v)) := by
  simp only [chiralMass,chiralPair,List.map_append,List.prod_append,List.map_cons,List.prod_cons]
  rw [← mul_assoc (w.map colourPair).prod,colourPair_commute,mul_assoc (colourPair p)]

end
end Paper.Occupied
