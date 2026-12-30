import GaugeSeries

/-! Follow the literal contact subtraction, including every moving row,
before using the mixed-pair reduction. All rows share one gauge argument. -/
set_option autoImplicit false
noncomputable section
open Actual1655 Contact1655 Finset
open scoped Matrix
namespace Gauge1655
variable {Ω I R : Type} {G : IntGood Ω}

theorem seriesAlt (w : Ω → ℂ → R → ℂ) (a : Ω → ℂ → List R → ℂ)
    (hw : ∀ i, Series G (fun x m => w x m i)) (ha : ∀ t, Series G (fun x m => a x m t))
    (l : List R) : Series G (fun x m => alt (w x m) l (a x m)) := by
  induction l generalizing a with
  | nil => exact seriesConst G 0
  | cons r rs ih =>
    simp only [alt]
    exact seriesSub (seriesMul (hw r) (ha rs))
      (ih (fun x m t => a x m (r :: t)) fun t => ha (r :: t))

theorem seriesNormal (H : Ω → ℂ → R → R → ℂ) (a : Ω → ℂ → List R → ℂ)
    (hH : ∀ i j, Series G (fun x m => H x m i j)) (ha : ∀ t, Series G (fun x m => a x m t))
    (n : ℕ) (l keep : List R) :
    Series G (fun x m => normal (H x m) (a x m) n l keep) := by
  induction n generalizing l keep with
  | zero =>
    cases l
    · exact ha keep
    · exact seriesConst G 0
  | succ n ih =>
    cases l with
    | nil => exact ha keep
    | cons r rs =>
      simp only [normal]
      exact seriesSub (ih rs (r :: keep))
        (seriesAlt (fun x m => H x m r) (fun x m t => normal (H x m) (a x m) n t keep)
          (hH r) (fun t => ih t keep) rs)

variable [Fintype I] [LinearOrder I]

/-- No gap of the massive matrix or nonvanishing vacuum is needed. -/
theorem seriesWave (A : Ω → ℂ → Mat I) (sk : ∀ x m, (A x m)ᵀ = -(A x m))
    (ha : ∀ i j, Series G (fun x m => A x m i j)) (s : Finset I) :
    Series G (fun x m => exponential (A x m) s) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases h : s = ∅
    · subst s
      simp only [exp_vac]
      exact seriesConst G 1
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr h
    simp only [row_step _ (sk _ _) s i hi]
    exact seriesMul (seriesConst G _) (seriesSum (s.erase i) _ fun j _ =>
      seriesMul (ha i j) (seriesMul (seriesConst G _) (ih _
        (Finset.ssubset_of_subset_of_ssubset (erase_subset j _) (erase_ssubset hi)))))

theorem seriesInsert (E : Ω → ℂ → R → Row I)
    (hE : ∀ r i, Series G (fun x m => E x m r i))
    (A : Ω → ℂ → Mat I) (tail : Ω → ℂ → Rows I)
    (h : ∀ s, Series G (fun x m => actRows false (exponential (A x m)) (tail x m) s))
    (keep : List R) (s : Finset I) :
    Series G (fun x m => actRows false (exponential (A x m))
      (keep.map (E x m) ++ tail x m) s) := by
  induction keep generalizing s with
  | nil => exact h s
  | cons r rs ih =>
    change Series G (fun x m => emit (E x m r)
      (actRows false (exponential (A x m)) (rs.map (E x m) ++ tail x m)) s)
    simp only [emit_at]
    exact seriesSum s _ fun j _ =>
      seriesMul (hE r j) (seriesMul (seriesConst G _) (ih (s.erase j)))

/-- R is a source label type, e.g. a tag, plane and test profile.
Both equation and ordinary rows sample the same map. The lists may differ. -/
structure Data (G : IntGood Ω) (I R : Type) [Fintype I] [LinearOrder I] where
  C : Mat I
  D : Ω → Mat I
  probe : Ω → R → Row I
  inv : (-C)*C = 1
  skew : Cᵀ = -C
  start : ∀ x, (C*D x)ᵀ = -(C*D x)
  entries : ∀ i j, G.good (fun x => D x i j)
  probes : ∀ r i, G.good (fun x => probe x r i)

variable (d : Data G I R) (u v : ℂ)

def skewBlock (x : Ω) (m : ℂ) := affine (d.C * d.D x) d.C m
def eqRow (x : Ω) (m : ℂ) (r : R) := row (u • d.probe x r) (massOp (d.D x) m)
def contact (x : Ω) (m : ℂ) (r s : R) :=
  Contact1655.prod (row (u • d.probe x r) (massOp (d.D x) m * (-d.C))) (u • d.probe x s)
def ordRow (x : Ω) (r : R) := v • d.probe x r
def raw (os : List R) (x : Ω) (m : ℂ) (keep : List R) :=
  ordinary (skewBlock d x m) (keep.map (eqRow d u x m) ++ os.map (ordRow d v x))
def value (es os : List R) (x : Ω) (m : ℂ) :=
  physical (d.D x) (-d.C) u v m (es.map (d.probe x)) (os.map (d.probe x))
    (ordinary (skewBlock d x m))

theorem seriesMassEntry (i j : I) : Series G (fun x m => massOp (d.D x) m i j) := by
  simp only [massOp,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  exact seriesAdd (seriesMul (seriesMass G) (seriesConst G _))
    (seriesMul (seriesSub (seriesConst G 1) (seriesMass G)) (seriesFixed G (d.entries i j)))

theorem seriesBlock (i j : I) : Series G (fun x m => skewBlock d x m i j) := by
  simp only [skewBlock,mass_op,Matrix.mul_apply]
  exact seriesSum univ _ fun k _ => seriesMul (seriesConst G _) (seriesMassEntry d k j)

theorem seriesEquation (r : R) (j : I) : Series G (fun x m => eqRow d u x m r j) := by
  simp only [eqRow,row,Pi.smul_apply,smul_eq_mul]
  exact seriesSum univ _ fun i _ =>
    seriesMul (seriesFixed G (G.mul (G.const u) (d.probes r i))) (seriesMassEntry d i j)

theorem seriesContact (r s : R) : Series G (fun x m => contact d u x m r s) := by
  simp only [contact,Contact1655.prod,row,Pi.smul_apply,smul_eq_mul,Matrix.mul_apply]
  exact seriesSum univ _ fun j _ => seriesMul (seriesSum univ _ fun i _ =>
    seriesMul (seriesFixed G (G.mul (G.const u) (d.probes r i)))
      (seriesSum univ _ fun k _ => seriesMul (seriesMassEntry d i k) (seriesConst G _)))
    (seriesFixed G (G.mul (G.const u) (d.probes s j)))

theorem seriesRaw (os keep : List R) : Series G (fun x m => raw d u v os x m keep) := by
  have h := seriesWave (skewBlock d) (fun x m => affine_skew _ _ (d.start x) d.skew m)
    (seriesBlock d)
  have ho := seriesInsert (fun x _ => ordRow d v x)
    (fun r i => seriesFixed G (G.mul (G.const v) (d.probes r i)))
    (skewBlock d) (fun _ _ => []) h os
  simp only [List.append_nil] at ho
  exact seriesInsert (eqRow d u) (seriesEquation d u) (skewBlock d)
    (fun x _ => os.map (ordRow d v x)) ho keep univ

theorem expandValue (es os : List R) (x : Ω) (m : ℂ) :
    value d u v es os x m =
      (-1:ℂ)^((es.length + os.length).choose 2) *
        normal (contact d u x m) (raw d u v os x m) es.length es.reverse [] := by
  simp only [value,physical,ordinaryRows,List.length_map,← List.map_reverse,List.map_map]
  rw [show ([] : Rows I) = ([] : List R).map (d.probe x) by rfl,normal_map]
  simp only [List.map_map]
  rfl

theorem seriesPhysical (es os : List R) : Series G (value d u v es os) := by
  rw [show value d u v es os = _ from funext fun x => funext fun m => expandValue d u v es os x m]
  exact seriesMul (seriesConst G _) (seriesNormal _ _ (seriesContact d u)
    (seriesRaw d u v os) _ _ _)

end Gauge1655
