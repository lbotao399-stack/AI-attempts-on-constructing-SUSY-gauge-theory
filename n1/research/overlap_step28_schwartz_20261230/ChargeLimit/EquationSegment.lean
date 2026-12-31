import ChargeLimit.EquationTurn
import ChargeLimit.CloverDouble

/-! Disjoint fine edges and the exact two-link change under either turn.
All periods, including one. The untouched end stays fixed. -/

noncomputable section
open Paper Matrix MeasureTheory Complex
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Equation
variable {N : ℕ+} {r : Bool} {x : Lattice N} {i : Fin 4} {a : Fin 3}

def spot (r : Bool) (e : Edge N) : Edge (N*2) :=
  (if r then fineSite e.1 + unitStep e.2 else fineSite e.1,e.2)

theorem spot_eq_iff {r s : Bool} {l e : Edge N} :
    spot r l = spot s e ↔ r = s ∧ l = e := by
  constructor
  · rintro h
    obtain ⟨x,i⟩ := l
    obtain ⟨y,j⟩ := e
    have : i = j := congrArg Prod.snd h
    subst j
    have z := congrArg Prod.fst h
    cases r <;> cases s <;> simp only [spot,Bool.false_eq_true,↓reduceIte] at z
    · exact ⟨rfl,Prod.ext (site_injective z) rfl⟩
    · exact (site_odd x y i z.symm).elim
    · exact (site_odd y x i z).elim
    · exact ⟨rfl,Prod.ext (site_injective (add_right_cancel z)) rfl⟩
  rintro ⟨rfl,rfl⟩
  rfl

def coarse (r : Bool) (x : Lattice N) (i : Fin 4) : Edge N :=
  (if r then x - unitStep i else x,i)

lemma incoming (x : Lattice N) (i : Fin 4) :
    spot true (coarse true x i) = (fineSite x - unitStep i,i) := by
  simp [spot,coarse,Clover.site_back]

lemma untouched {e l : Edge N} (h : l ≠ e) (r : Bool) (a : Fin 3) (t : ℝ)
    (U : GaugeField N) : turn r e a t U l = U l := by
  cases r <;> simp [right,show turn false e a t U = turnLink e a t U from rfl,turnLink,h]

lemma spectator (r : Bool) (e l : Edge N) (a : Fin 3) (t : ℝ) (U : GaugeField (N*2)) :
    turn r (spot r e) a t U (spot (!r) l) = U (spot (!r) l) :=
  untouched (by simp [spot_eq_iff]) r a t U

theorem transport (r : Bool) (e : Edge N) (a : Fin 3) (t : ℝ) (U : GaugeField (N*2)) :
    fermionLinks (turn r (spot r e) a t U) = turn r e a t (fermionLinks U) := by
  cases r
  · exact links_turn e.1 e.2 _ _ _
  funext l
  change turn true (spot true e) a t U (spot false l) *
    turn true (spot true e) a t U (spot true l) = _
  rw [show spot false l = spot (!true) l from rfl, spectator]
  by_cases h : l = e
  · subst l
    simp only [right,Function.update_self,← mul_assoc]
    rfl
  rw [untouched (by simp [spot_eq_iff,h]),untouched h]
  rfl

theorem oriented (r : Bool) (x : Lattice N) (i : Fin 4) (a : Fin 3)
    (t : ℝ) (U : GaugeField (N*2)) :
    Clover.link (fermionLinks (turn r (spot r (coarse r x i)) a t U)) x i r =
      arc a t * Clover.link (fermionLinks U) x i r := by
  rw [transport]
  cases r <;> simp [Clover.link,coarse,turn,turnLink,mirror,_root_.mul_inv_rev]

end ChargeLimit.Equation
