import ChiralSource

/-! Quaternionic two-pair inequality at arbitrary nonnegative source values. -/
namespace Paper.Occupied
set_option maxHeartbeats 800000
open Matrix ConnectedCutoff
noncomputable section
variable {N : ℕ+} (cut : Lattice N) (U : GaugeField N)
    (s : (Lattice N × Bool) × Fin 3 → ℝ)
    (v : List ((Lattice N × Bool) × Fin 3))

private theorem chiral_conj (hs : ∀ i, 0 ≤ s i) (X Y : Grassmann N) (a : ℂ)
    (h : ∀ w : List ((Lattice N × Bool) × Fin 3), star (fiber cut U ((w.map colourPair).prod * X) / sigmaConstant N) =
      a * (fiber cut U ((w.map colourPair).prod * Y) / sigmaConstant N)) :
    star (chiralPair cut U s v X) = a * chiralPair cut U s v Y := by
  refine chiral_source_induction (fun y => ∀ w, star (chiralPair cut U y w X) =
    a * chiralPair cut U y w Y) ?_ ?_ s hs v
  · intro w
    rw [chiralPair_zero,chiralPair_zero,h]
  · intro y p t _ ih w
    rw [chiralPair_update,chiralPair_update cut U y w p t Y,star_add,star_mul',ih,ih,
      Complex.star_def,Complex.conj_ofReal]
    ring

private theorem chiral_plucker (i j k l : Component N) :
    let A := chiralPair cut U s v
    A 1 * A (gen i * gen j * gen k * gen l) =
      A (gen i * gen j) * A (gen k * gen l) -
      A (gen i * gen k) * A (gen j * gen l) +
      A (gen i * gen l) * A (gen j * gen k) := by
  let M := kernel cut U + ((first (n:=Component N))ᵀ * chiralSource s : Matrix (Component N ⊕ Component N) (Component N) ℂ) * (first (n:=Component N))
  let f : Grass (Component N ⊕ Component N) →ₗ[ℂ] ℂ :=
    berezinOn.comp (LinearMap.mulLeft ℂ (gaussianOn M))
  have hf : ∀ p x, f (deriv p x + x * slopeForm M p) = 0 := by
    apply (gaussian_iff _ _).mpr
    intro x
    simp only [f,LinearMap.comp_apply,LinearMap.mulLeft_apply]
    rw [gaussian_commute _ Paper.top,gaussian_top,berezin_top,one_mul]
  obtain ⟨w,hw⟩ := colourPair_prod_word v
  have hgen (p : Component N) : subst first (gen p) = gen (Sum.inl p) := by
    rw [subst_gen]
    simp [first,Matrix.one_apply]
  have hword : subst first (word w) = word (w.map Sum.inl) := by
    clear hw
    induction w with
    | nil => simp [word]
    | cons p w ih =>
      have hc {n : Type} [DecidableEq n] [Fintype n] (p : n) (l : List n) :
          word (p::l) = gen p * word l := by simp [word]
      rw [hc,map_mul,hgen,ih,List.map_cons,hc]
  have hg : subst first (gaussianOn (chiralSource s)) =
      gaussianOn (((first (n:=Component N))ᵀ * chiralSource s : Matrix (Component N ⊕ Component N) (Component N) ℂ) * (first (n:=Component N))) := by
    change subst first (grassExp (form _)) = grassExp (form _)
    rw [exp_subst _ (form_body _)]
    exact congrArg grassExp (subst_form _ _)
  have ha (x : Grassmann N) :
      chiralPair cut U s v x = f (word (w.map Sum.inl) * subst first x) / sigmaConstant N := by
    rw [chiralPair,hw,fiber_apply,map_mul (subst first),map_mul (subst first),hword,hg,
      ← mul_assoc,← gaussian_add]
    rfl
  have he := gaussian_plucker M f hf (w.map Sum.inl)
    (Sum.inl i) (Sum.inl j) (Sum.inl k) (Sum.inl l)
  dsimp only
  simp only [ha,map_mul,map_one,hgen,div_mul_div_comm,← sub_div,← add_div]
  dsimp only [LinearMap.comp_apply,LinearMap.mulLeft_apply] at he
  exact congrArg (fun z : ℂ => z / (sigmaConstant N * sigmaConstant N)) he

theorem chiral_squares (hu : Regular U) (hs : ∀ i, 0 ≤ s i)
    (p q : (Lattice N × Bool) × Fin 3) :
    let A := chiralPair cut U s v
    chiralMass cut U s (p::v) * chiralMass cut U s (q::v) -
      chiralMass cut U s v * chiralMass cut U s (p::q::v) =
      (if p.1.2 = q.1.2 then (1:ℝ) else -1) *
        (‖A (gen (colourLeft p) * gen (colourLeft q))‖ ^ 2 +
          ‖A (gen (colourLeft p) * gen (colourRight q))‖ ^ 2) := by
  intro A
  have hl := chiral_conj cut U s v hs _ _ _ (fun w => fiber_pair_LL_word cut U hu w p q)
  have hr := chiral_conj cut U s v hs _ _ _ (fun w => fiber_pair_LR_word cut U hu w p q)
  have hsq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
    rw [Complex.sq_norm,Complex.star_def,Complex.mul_conj]
  have ha (r : (Lattice N × Bool) × Fin 3) (w : List _) (X : Grassmann N) :
      chiralPair cut U s (r::w) X = chiralPair cut U s w (colourPair r * X) := by
    rw [chiralPair,chiralPair,List.map_cons,List.prod_cons,← colourPair_commute r,mul_assoc]
  have hp : A 1 * A (colourPair p * colourPair q) =
      A (colourPair p) * A (colourPair q) -
      A (gen (colourLeft p) * gen (colourLeft q)) * A (gen (colourRight p) * gen (colourRight q)) +
      A (gen (colourLeft p) * gen (colourRight q)) * A (gen (colourRight p) * gen (colourLeft q)) := by
    have e := chiral_plucker cut U s v (colourLeft p) (colourRight p) (colourLeft q) (colourRight q)
    dsimp only at e
    rw [mul_assoc (gen (colourLeft p) * gen (colourRight p))] at e
    exact e
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_add,
    chiralMass_cast cut U s _ hu hs,ha,mul_one,hsq]
  rw [colourPair_commute p (colourPair q),hp,hl,hr,colourChirality_mul]
  split <;> push_cast <;> ring

theorem chiralMass_pair_le (hu : Regular U) (hs : ∀ i, 0 ≤ s i)
    (p q : (Lattice N × Bool) × Fin 3) (h : p.1.2 = q.1.2) :
    chiralMass cut U s (p::q::v) * chiralMass cut U s v ≤
      chiralMass cut U s (p::v) * chiralMass cut U s (q::v) := by
  rw [mul_comm,← sub_nonneg,chiral_squares cut U s v hu hs p q,if_pos h]
  positivity

end
end Paper.Occupied
