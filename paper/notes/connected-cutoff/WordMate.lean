import PairSpin
import FiberExchange
import WordExchange

/-! # Quaternionic partners of arbitrary open words in the doubled integral -/
namespace Paper.Occupied
noncomputable section
variable {N : ℕ+} (cut : Lattice N) (U : GaugeField N)

/-- The other spin in the same chiral colour pair, in the physical spin basis. -/
def spinMate (p : Component N) : Component N :=
  if p = colourLeft (spinColour p) then colourRight (spinColour p) else colourLeft (spinColour p)

theorem spinMate_left (q : (Lattice N × Bool) × Fin 3) :
    spinMate (colourLeft q) = colourRight q := by
  obtain ⟨⟨x,u⟩,a⟩ := q
  cases u <;> simp [spinMate,spinColour,colourLeft,colourRight]

theorem spinMate_right (q : (Lattice N × Bool) × Fin 3) :
    spinMate (colourRight q) = colourLeft q := by
  obtain ⟨⟨x,u⟩,a⟩ := q
  cases u <;> simp [spinMate,spinColour,colourLeft,colourRight]

theorem spinColour_mate (p : Component N) : spinColour (spinMate p) = spinColour p := by
  obtain ⟨x,a,i⟩ := p
  fin_cases a <;> simp [spinMate,spinColour,colourLeft,colourRight]

theorem spinMate_twice (p : Component N) : spinMate (spinMate p) = p := by
  rcases spinColour_cases p with h|h <;> rw [h] <;> simp only [spinMate_left,spinMate_right]

theorem subst_mate_word (w : List (Component N)) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ subst (onSpin realForm) (word w) = c • word (w.map spinMate) := by
  induction w with
  | nil => exact ⟨1,by simp,by simp [word]⟩
  | cons p w ih =>
    obtain ⟨c,hc,hw⟩ := ih
    have hs : ∃ d : ℂ, ‖d‖ = 1 ∧ subst (onSpin realForm) (gen p) = d • gen (spinMate p) := by
      have hh (q : (Lattice N × Bool) × Fin 3) : ‖colourChirality q‖ = 1 := by
        unfold colourChirality
        split <;> simp
      rcases spinColour_cases p with h|h
      · rw [h,spinMate_left]
        exact ⟨_, hh _, subst_colourLeft _⟩
      · rw [h,spinMate_right]
        exact ⟨_, by rw [norm_neg,hh], subst_colourRight _⟩
    obtain ⟨d,hd,hp⟩ := hs
    refine ⟨d*c,by rw [norm_mul,hd,hc,one_mul],?_⟩
    change subst _ (gen p * word w) = _ • (gen (spinMate p) * word (w.map spinMate))
    rw [map_mul,hp,hw,smul_mul_smul_comm]

variable (v : List ((Lattice N × Bool) × Fin 3))

def pairedReading : Grassmann N →ₗ[ℂ] ℂ :=
  (sigmaConstant N)⁻¹ • (fiber cut U).comp (LinearMap.mulLeft ℂ (v.map colourPair).prod)

theorem pairedReading_eq (x : Grassmann N) :
    pairedReading cut U v x = fiber cut U ((v.map colourPair).prod * x) / sigmaConstant N := by
  simp [pairedReading,div_eq_mul_inv,mul_comm]

theorem pairedReading_exchange (x y : Grassmann N) :
    (∑ p, pairedReading cut U v (deriv p x) * pairedReading cut U v (y * gen p)) +
      (∑ p, pairedReading cut U v (x * gen p) * pairedReading cut U v (deriv p y)) = 0 := by
  obtain ⟨l,hl⟩ := colourPair_prod_word v
  simp only [pairedReading_eq,hl]
  exact fiber_word_exchange cut U l x y

theorem pairedReading_conj (hu : Regular U) (w : List (Component N)) :
    star (pairedReading cut U v (word w)) =
      pairedReading cut U v (subst (onSpin realForm) (word w)) := by
  have hv : subst (onSpin realForm) (v.map colourPair).prod = (v.map colourPair).prod := by
    induction v with
    | nil => simp
    | cons p v ih => rw [List.map_cons,List.prod_cons,map_mul,subst_colourPair,ih]
  obtain ⟨l,hl⟩ := colourPair_prod_word v
  have he := fiber_word_conj cut U hu (l ++ w)
  rw [word_append,← hl,map_mul (subst (onSpin realForm)),hv] at he
  rw [pairedReading_eq,pairedReading_eq]
  exact he

end
end Paper.Occupied
