import PhysicalSector.Wick
import PhysicalSector.Differences

/-! Only the words on the finite list of translates enter the limit. -/

noncomputable section
open Filter GoT
open scoped Topology
namespace PhysicalSector

def offset (a : E4) (y : Fin 4 → ℤ) : Fin 4 → E4 := fun j => y j • a

theorem grid_map (a : E4) : grid.map (offset a) = shifts (fun _ => a) := by
  have tuple (i j k l : ℤ) :
      offset a ![i,j,k,l] = ![i • a,j • a,k • a,l • a] := by
    funext r
    fin_cases r <;> rfl
  simp only [grid, List.map_cons, List.map_nil, tuple, zero_smul, one_smul, shifts]

theorem cube_offset (l : List (Fin 4 → ℤ)) (a : E4) (g : (Fin 4 → E4) → ℂ)
    (y : Fin 4 → ℤ) :
    cube l (fun z => g (offset a z)) y = differences (l.map (offset a)) g (offset a y) := by
  induction l generalizing y with
  | nil => rfl
  | cons b l ih =>
    have add : offset a (y+b) = offset a y + offset a b :=
      funext fun i => add_smul (y i) (b i) a
    rw [cube, List.map_cons, differences, ih, ih, add]

theorem cube_grid (a : E4) (g : (Fin 4 → E4) → ℂ) :
    cube grid (fun z => g (offset a z)) 0 = differences (shifts (fun _ => a)) g 0 := by
  have z : offset a 0 = 0 := by ext1 i; simp [offset]
  rw [cube_offset, grid_map, z]

def sites : List (Fin 4 → ℤ) → (Fin 4 → ℤ) → List (Fin 4 → ℤ)
  | [], y => [y]
  | a :: l, y => sites l y ++ sites l (y + a)

theorem sites_length (l : List (Fin 4 → ℤ)) (y : Fin 4 → ℤ) :
    (sites l y).length = 2 ^ l.length := by
  induction l generalizing y with
  | nil => rfl
  | cons _ _ ih => simp only [sites, List.length_append, ih, List.length_cons, pow_succ, mul_two]

theorem cube_limit {ι : Type*} {p : Filter ι} {l : List (Fin 4 → ℤ)}
    {f : ι → (Fin 4 → ℤ) → ℂ} {g : (Fin 4 → ℤ) → ℂ} {y : Fin 4 → ℤ}
    (h : ∀ z ∈ sites l y, Tendsto (fun i => f i z) p (𝓝 (g z))) :
    Tendsto (fun i => cube l (f i) y) p (𝓝 (cube l g y)) := by
  induction l generalizing y with
  | nil => exact h _ (List.mem_singleton_self y)
  | cons a l ih =>
    rw [sites] at h
    exact (ih (y := y) (fun z hz => h z (List.mem_append_left _ hz))).sub
      (ih (y := y+a) (fun z hz => h z (List.mem_append_right _ hz)))

theorem cube_rat (l : List (Fin 4 → ℤ)) (g : (Fin 4 → ℤ) → ℚ) (y : Fin 4 → ℤ) (d : ℂ) :
    cube l (fun z => (g z : ℂ) / d) y = (cube (K := ℚ) l g y : ℂ) / d := by
  induction l generalizing y with
  | nil => rfl
  | cons _ _ ih => simp only [cube, ih, Rat.cast_sub, sub_div]

theorem wick_ne :
    cube grid (fun z => (wick z : ℂ) / (Real.pi : ℂ)^8) 0 ≠ 0 := by
  rw [cube_rat, wick_value]
  have h : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  exact div_ne_zero (by norm_num) (pow_ne_zero _ h)

#print axioms PhysicalSector.offset
#print axioms PhysicalSector.grid_map
#print axioms PhysicalSector.cube_offset
#print axioms PhysicalSector.cube_grid
#print axioms PhysicalSector.sites
#print axioms PhysicalSector.sites_length
#print axioms PhysicalSector.cube_limit
#print axioms PhysicalSector.cube_rat
#print axioms PhysicalSector.wick_ne
end PhysicalSector
