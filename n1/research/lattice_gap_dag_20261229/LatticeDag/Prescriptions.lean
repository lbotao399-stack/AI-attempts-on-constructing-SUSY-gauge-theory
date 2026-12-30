import LatticeDag.SameLimit
import LatticeDag.Scalar

/-!
# The renormalization of the notes, for all dimensions

`Names.lean` lists four conditions on the one map `P.R`. Here is what the notes really give: one map for each highest dimension, with its
properties modulo fields that are 0 in the limit (`Prescriptions`). From this, `exists_one` proves that one map has all the properties.
-/

noncomputable section

open scoped BigOperators Topology
open Filter LatticeGap LatticeDag.Symmetry

namespace LatticeDag.OneMap

variable {tr : Trajectory}

/-- The bare plus bilinear times the scalar `Z`. -/
def plusFam (Z : ℕ → ℕ → ℝ) : Fam := fun i N => Finsupp.single [] ((Z i N : ℂ) • Xi.plusRaw)

/-- **A step, not a leaf.** The properties of the fields of the notes. `R n` is the prescription for the fields up to dimension `n / 2`; `𝓕` contains
the fields of all `R n` and the plus bilinear, and is stable under the symmetries. `R` and `𝓕` are parameters: nothing here ties them to the notes.
"Some `R`, `𝓕` have these properties" says no more than the conclusion of `exists_one` (`Checks/Trivial.lean`, `prescriptions_iff`). To make a leaf of
it one has to define the prescriptions of the notes in Lean first. Modulo fields of `𝓕` that are 0 in the limit:
* `refl`, `par`: a prescription commutes with the reflections of the lattice and with parity (the notes even claim it exactly for one prescription);
* `older`: an older field in the new prescription is an older field of the old prescription;
* `plus`: in dimension 3 the plus bilinear, times `Z`, is the field of its label up to a factor. The fields that the notes normalize at a scale mix the two
  chiralities by a real symmetric 2×2 matrix (OA Running witness (15), (16)), so for this clause `R n` is the prescription after the inverse change of basis. The
  change commutes with the reflections and with parity.
The trajectory is already thinned, so that the correlation functions of `𝓕` that are named here converge.
Source: OA Fields of all dimensions, Theorem 4 (b), with one trajectory for each dimension; one trajectory for all: OA Schedule columns, products, derivatives and
limits. `older`: OA Schedule older fields, Theorem 2 (b), (c) and (9), written for dimensions up to 9/2 only. OA Schedule reflection §5 (13), (14).
Owner: nobody. Closest merged: nothing found. -/
structure Prescriptions (tr : Trajectory) (Z : ℕ → ℕ → ℝ) (R : ℕ → Renormalization tr) (𝓕 : Submodule ℂ Fam) : Prop where
  mem : ∀ n V, fam (R n) V ∈ 𝓕
  plus_mem : plusFam Z ∈ 𝓕
  frefl_mem : ∀ μ, ∀ F ∈ 𝓕, frefl μ F ∈ 𝓕
  fpar_mem : ∀ F ∈ 𝓕, fpar F ∈ 𝓕
  refl : ∀ n, 6 ≤ n → ∀ μ, ∀ V ∈ Label.dim n, fam (R n) (lrefl μ V) - frefl μ (fam (R n) V) ∈ null tr 𝓕
  par : ∀ n, 6 ≤ n → ∀ V ∈ Label.dim n, fam (R n) (lpar V) - fpar (fam (R n) V) ∈ null tr 𝓕
  older : ∀ n, 6 ≤ n → ∀ V ∈ Label.dim n, ∃ W ∈ Label.dim n, fam (R (n + 1)) V - fam (R n) W ∈ null tr 𝓕
  plus : ∃ c : ℂ, c ≠ 0 ∧ ∃ V ∈ Label.dim 6, V.1 = c • classicalZero.mkQ Xi.plusRaw ∧ fam (R 6) V - plusFam Z ∈ null tr 𝓕

/-- What one map `R` has to satisfy. `all`: every field of a prescription is a field of `R` with a label of the same dimension. -/
structure One (tr : Trajectory) (Z : ℕ → ℕ → ℝ) (R : ℕ → Renormalization tr) (𝓕 : Submodule ℂ Fam) (R' : Renormalization tr) : Prop where
  covariant : Covariant R'
  mem : ∀ V, fam R' V ∈ 𝓕
  all : ∀ n, 6 ≤ n → ∀ V ∈ Label.dim n, ∃ W ∈ Label.dim n, fam (R n) V - fam R' W ∈ null tr 𝓕
  plus : ∃ c : ℂ, c ≠ 0 ∧ ∃ V ∈ Label.dim 6, V.1 = c • classicalZero.mkQ Xi.plusRaw ∧ fam R' V - plusFam Z ∈ null tr 𝓕

theorem exists_one {Z : ℕ → ℕ → ℝ} {R : ℕ → Renormalization tr} {𝓕 : Submodule ℂ Fam} (h : ReflectedIntegral tr) (p : Prescriptions tr Z R 𝓕) :
    ∃ R', One tr Z R 𝓕 R' := by
  obtain ⟨R', c, h0, a, m⟩ := exists_covariant 6 R (null tr 𝓕) (null_refl h p.frefl_mem) (null_par p.fpar_mem) p.refl p.par p.older
  refine ⟨R', c, fun V => ?_, a, ?_⟩
  · have h1 : null tr 𝓕 ≤ 𝓕 := fun F hF => hF.1
    have h2 : (⨆ n, LinearMap.range (fam (R n))) ≤ 𝓕 := iSup_le fun n => by rintro _ ⟨W, rfl⟩; exact p.mem n W
    exact sup_le h2 h1 (m V)
  · obtain ⟨c, hc, V, hV, e, d⟩ := p.plus
    exact ⟨c, hc, V, hV, e, by simpa using add_mem (h0 V hV) d⟩

/-! ## The plus bilinear -/

theorem field_plusFam {P : Programme} (X : Xi.Auxiliary P) (i N : ℕ) (f : GoT.Test) : field P.tr i N (plusFam X.Z) f = Xi.plusA X i N f := by
  have e : smear P.tr i N (plusFam X.Z) f = Xi.plusSmear X i N f := by
    funext U
    simp only [smear, plusFam, Xi.plusSmear, Finset.smul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finsupp.sum_single_index (by simp), map_smul, smul_comm (X.Z i N : ℂ), smul_comm (X.Z i N : ℂ)]
    rfl
  rw [field_eq, e]; rfl

/-- A word whose first field is any field. -/
theorem corr_cons {tr : Trajectory} (R : Renormalization tr) (i N : ℕ) (F : Fam) (f : GoT.Test) (l : Xi.Word Label) :
    corr tr i N (Fin.cons F fun j : Fin l.length => fam R (l.get j).1) (Fin.cons f fun j : Fin l.length => (l.get j).2) =
      expect (tr.β i N) (tr.m i N) fun U => field tr i N F f U * (l.map fun p => R.field i N p.1 p.2 U).prod := by
  unfold corr
  congr 1
  funext U
  rw [List.ofFn_succ, List.prod_cons]
  congr 2
  conv_rhs => rw [← List.ofFn_get l, List.map_ofFn]
  rfl

/-- `P.R` sends the label of the plus bilinear to `Z` times the bare plus bilinear, up to a factor and up to a field that is 0 in the limit beside the
fields of `P.R`. A condition on the choice of `P.R` and `Z`: the map of `exists_one` has it (`One.carriesPlus`). -/
def CarriesPlus {P : Programme} (X : Xi.Auxiliary P) : Prop :=
  ∃ 𝓕 : Submodule ℂ Fam, (∀ V, fam P.R V ∈ 𝓕) ∧
    ∃ c : ℂ, c ≠ 0 ∧ ∃ V : Label, V.1 = c • classicalZero.mkQ Xi.plusRaw ∧ fam P.R V - plusFam X.Z ∈ null P.tr 𝓕

theorem One.carriesPlus {P : Programme} {X : Xi.Auxiliary P} {R : ℕ → Renormalization P.tr} {𝓕 : Submodule ℂ Fam} (h : One P.tr X.Z R 𝓕 P.R) :
    CarriesPlus X :=
  let ⟨c, hc, V, _, e, d⟩ := h.plus
  ⟨𝓕, h.mem, c, hc, V, e, d⟩

/-- The plus bilinear is a renormalized field of `P.R`. -/
theorem plusRenormalized_of_carries {P : Programme} (X : Xi.Auxiliary P) (h : CarriesPlus X) : Xi.PlusRenormalized X := by
  intro s _
  obtain ⟨𝓕, mem, c, hc, V, e, d⟩ := h
  refine ⟨c, V, hc, e, fun f l hl => ?_⟩
  have d' : plusFam X.Z - fam P.R V ∈ null P.tr 𝓕 := by simpa using neg_mem d
  have hs : Separated (Fin.cons f fun j : Fin l.length => (l.get j).2 : Fin (l.length + 1) → GoT.Test) := by
    obtain ⟨h1, h2⟩ := hl
    rw [List.pairwise_cons] at h2
    have m : ∀ j : Fin l.length, (l.get j).2 ∈ Xi.tests l := fun j => List.mem_map_of_mem (f := Prod.snd) (List.get_mem l j)
    have h3 : ∀ i j : Fin l.length, i < j → Disjoint (tsupport (l.get i).2) (tsupport (l.get j).2) := by
      have := List.pairwise_map.1 h2.2
      exact List.pairwise_iff_get.1 this
    refine ⟨fun j => ?_, fun i j => ?_⟩
    · refine Fin.cases (h1 f (by simp)) (fun j => ?_) j
      simpa using h1 _ (List.mem_cons_of_mem _ (m j))
    · refine Fin.cases (Fin.cases (fun n => absurd rfl n) (fun j _ => ?_) j) (fun i => Fin.cases (fun _ => ?_) (fun j n => ?_) j) i
      · simpa using h2.1 _ (m j)
      · simpa using (h2.1 _ (m i)).symm
      · rcases lt_or_gt_of_ne (fun q => n (congrArg _ q) : i ≠ j) with q | q
        · simpa using h3 i j q
        · simpa using (h3 j i q).symm
  have key := d'.2 _ (Fin.cons (plusFam X.Z - fam P.R V) fun j : Fin l.length => fam P.R (l.get j).1) _ 0
    (fun j => Fin.cases d'.1 (fun j => by simpa using mem _) j) hs rfl
  have e1 : ∀ i N, corr P.tr i N (Fin.cons (plusFam X.Z - fam P.R V) fun j : Fin l.length => fam P.R (l.get j).1)
      (Fin.cons f fun j : Fin l.length => (l.get j).2) =
      LatticeGap.expect (P.tr.β i N) (P.tr.m i N) (fun U => Xi.plusA X i N f U * (l.map fun p => P.R.field i N p.1 p.2 U).prod) -
        Xi.corrA P.R i N ((V, f) :: l) := by
    intro i N
    have a := corr_add (tr := P.tr) i N (Fin.cons 0 fun j : Fin l.length => fam P.R (l.get j).1)
      (Fin.cons f fun j : Fin l.length => (l.get j).2) 0 (plusFam X.Z - fam P.R V) (fam P.R V)
    simp only [Fin.update_cons_zero, sub_add_cancel] at a
    rw [eq_sub_iff_add_eq]
    have b := corr_cons P.R i N (fam P.R V) f l
    have c := corr_cons P.R i N (plusFam X.Z) f l
    rw [field_plusFam] at c
    rw [← c, a, b]
    rfl
  obtain ⟨box, h1, h2⟩ := key
  refine ⟨box ∘ s.p, ?_, h2.comp s.hp.tendsto_atTop⟩
  filter_upwards [s.hp.tendsto_atTop.eventually h1] with i hi
  have := Tendsto.comp hi s.hc.tendsto_atTop
  simpa only [Function.comp_def, e1] using this

/-! ## The choice -/

/-- A renormalization is covariant if its coefficients are. They do not depend on the mass or on the coupling. -/
theorem covariant_of_ren {tr tr' : Trajectory} {R : Renormalization tr} {R' : Renormalization tr'} (e : R'.ren = R.ren) (h : Covariant R) :
    Covariant R' := by
  have k : ∀ V, fam R' V = fam R V := fun V => by funext i N; change R'.ren i N V = R.ren i N V; rw [e]
  exact ⟨fun μ V => by rw [k, k, h.refl], fun V => by rw [k, k, h.par]⟩

/-- **Choice, not a theorem.** `P.R` and the renormalization `D.R` at mass 0 commute with the reflections and with parity. The map of `exists_one` does
(`One.covariant`). `X.R0` has the coefficients of `D.R`: both are the fields at mass 0 (MG Periodic functional §1). Without `atZero` nothing ties `X.R0` to
the other data at positive mass, and the leaves of `Xi.lean` about it are false for a wrong one, for example for `X.R0 = 0`.
If `P.tr` has mass 0, one may take the coefficients of `P.R` for `D.R` (`covariant_of_ren`). For positive mass `P.R` has
further subtractions of lower dimension, so there `exists_one` is used twice, on `P.tr` and on `massless P.tr`. `plus` ties the scalar `X.Z` to `P.R`; it gives
`PlusRenormalized`. `shift`: the scalar `D.z` is free data, and the leaves about `D` are false for a wrong one, so what they need of it is stated here
(`Scalar.lean`); the notes have it for their averaged scalar. That the notes' fields can be chosen so is `Prescriptions.plus`, which is not proved. -/
structure Renorm {P : Programme} (X : Xi.Auxiliary P) (D : BoundsSplit.Notes P.tr) : Prop where
  fields : Covariant P.R
  notes : Covariant D.R
  atZero : X.R0.ren = D.R.ren
  generators : D.G = homogeneous
  reflection : ∀ μ V, D.θ μ V = lrefl (μ - 1) V
  scalar : ∀ V, lpar V = -V → ∀ i N f, D.z i N V f = 0
  linear : ∀ i N V, IsLinearMap ℂ (D.z i N V)
  shift : BoundsSplit.ScalarConditions D
  plus : CarriesPlus X

/-- `X.R0` is covariant, because its coefficients are those of `D.R`. -/
theorem Renorm.periodic {P : Programme} {X : Xi.Auxiliary P} {D : BoundsSplit.Notes P.tr} (h : Renorm X D) : Covariant X.R0 :=
  covariant_of_ren h.atZero h.notes

theorem Renorm.conventions {P : Programme} {X : Xi.Auxiliary P} {D : BoundsSplit.Notes P.tr} (h : Renorm X D) : BoundsSplit.Conventions D :=
  conventions_of_covariant h.notes h.generators h.reflection h.scalar h.linear

end LatticeDag.OneMap
