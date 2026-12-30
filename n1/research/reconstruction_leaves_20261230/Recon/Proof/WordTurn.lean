import Recon.Proof.TurnCont
import Recon.Proof.WordForm

/-! # `WordTurn`: words are continuous in the Lorentz map

The rotated label is a finite sum with continuous coefficients (`rot_sum`), the pulled back test function
is continuous into the Schwartz space (`pb_cont`),
and the word map with fixed labels is multilinear and bounded (`wordForm`). The letters are treated one after the other (`turn_cont`). -/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace Topology
open Filter Complex GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Sectors

namespace Recon.StTurn

/-- A multilinear map that is bounded by a product of seminorms is continuous along families that are continuous in the seminorm. -/
theorem multi_cont {X E H : Type} [TopologicalSpace X] [AddCommGroup E] [Module ℂ E] [NormedAddCommGroup H] [NormedSpace ℂ H] (p : Seminorm ℂ E)
    {n : ℕ} (J : MultilinearMap ℂ (fun _ : Fin n => E) H) (C : ℝ) (hJ : ∀ h, ‖J h‖ ≤ C * ∏ i, p (h i)) {u : X → Fin n → E}
    (hu : ∀ i a, Tendsto (fun b => p (u b i - u a i)) (𝓝 a) (𝓝 0)) : Continuous fun a => J (u a) := by
  letI : SeminormedAddCommGroup E := p.toAddGroupSeminorm.toSeminormedAddCommGroup
  letI : NormedSpace ℂ E := ⟨fun c x => (map_smul_eq_mul p c x).le⟩
  refine (J.mkContinuous C hJ).cont.comp (continuous_pi fun i => continuous_iff_continuousAt.mpr fun a => ?_)
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (hu i a)

/-- The matrix `conj A`. -/
abbrev bar (A : SL2) : SL2 := Matrix.SpecialLinearGroup.map (starRingEnd ℂ) A

/-- A rotated label is a finite sum of fixed labels with continuous coefficients. -/
theorem rot_sum {T : Theory} (hL : LabelSpaces T) (hR : LabelRotations T) (V : T.L) :
    ∃ (m : ℕ) (b : Fin m → T.L) (f : Fin m → SL2 → ℂ), (∀ i, Continuous (f i)) ∧ ∀ A, T.rot (A, bar A) V = ∑ i, f i A • b i := by
  obtain ⟨n, hn⟩ := hL.dim_top V
  haveI := hL.dim_finite n
  let b := Module.finBasis ℂ (T.dim n)
  choose ℓ hℓ using fun i => LinearMap.exists_extend (b.coord i)
  refine ⟨_, fun i => (b i : T.L), fun i A => ℓ i (T.rot (A, bar A) V), fun i => ?_, fun A => ?_⟩
  · obtain ⟨p, hp⟩ := hR.rot_poly V (ℓ i)
    simp only [hp]
    refine (MvPolynomial.continuous_eval p).comp (continuous_pi fun k => ?_)
    split_ifs
    · exact entry_cont _ _
    · exact continuous_conj.comp (entry_cont _ _)
  · let w : T.dim n := ⟨T.rot (A, bar A) V, hR.rot_dim _ n V hn⟩
    have e := congrArg Subtype.val (b.sum_repr w)
    rw [Submodule.coe_sum] at e
    refine e.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
    have := LinearMap.congr_fun (hℓ i) w
    rw [Submodule.coe_smul, ← Basis.coord_apply, ← this]
    rfl

variable {T : Theory} {K : List T.L → ℝ} {m : List T.L → Finset (ℕ × ℕ)} {ν : Values T} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {r : Combo T →ₗ[ℂ] H}

/-- A finite sum in one label. -/
theorem read_sum (reg : Regular T K m ν) (hr : Reads ν r) (l l' : List (T.L × Test)) (h : Test) {ι : Type} (s : Finset ι) (c : ι → ℂ) (b : ι → T.L) :
    r (Finsupp.single (l ++ (∑ i ∈ s, c i • b i, h) :: l') 1) = ∑ i ∈ s, c i • r (Finsupp.single (l ++ (b i, h) :: l') 1) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have := WordF.read_rel hr (l := l ++ ((0 : T.L), h) :: l') (l₁ := []) (l₂ := []) (a := 0) (b := 0) fun k => by
      have := reg.smul_label (k ++ l) l' 0 0 h
      simpa using this
    simpa using this
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]
    have := WordF.read_rel hr (l := l ++ (c i • b i + ∑ i ∈ s, c i • b i, h) :: l') (l₁ := l ++ (b i, h) :: l')
      (l₂ := l ++ (∑ i ∈ s, c i • b i, h) :: l') (a := c i) (b := 1) fun k => by
        simp only [← List.append_assoc, reg.add_label, reg.smul_label, one_mul]
    rwa [one_smul] at this

/-- The seminorms of the bound are continuous. -/
theorem sup_cont (S : Finset (ℕ × ℕ)) : Continuous fun h : Test => S.sup (schwartzSeminormFamily ℂ E4 ℂ) h := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i S _ ih =>
    simp only [Finset.sup_insert, Seminorm.sup_apply]
    exact ((schwartz_withSeminorms ℂ E4 ℂ).continuous_seminorm i).max ih

/-- Fixed labels, pulled back test functions. -/
theorem fixed_cont (reg : Regular T K m ν) (hr : Reads ν r) (l : List (T.L × Test)) :
    Continuous fun A : SL2 => r (Finsupp.single (l.map fun p => (p.1, GoT.pb A p.2)) 1) := by
  obtain ⟨J, C, S, -, e, b⟩ := wordForm reg hr fun i : Fin l.length => (l.get i).1
  have q (A : SL2) : (l.map fun p => (p.1, GoT.pb A p.2)) = List.ofFn fun i : Fin l.length => ((l.get i).1, GoT.pb A (l.get i).2) := by
    conv_lhs => rw [← List.ofFn_get l, List.map_ofFn]
    rfl
  simp only [q, ← e _]
  refine multi_cont (S.sup (schwartzSeminormFamily ℂ E4 ℂ)) J C b (u := fun A i => GoT.pb A (l.get i).2) fun i a => ?_
  have c := sup_cont S
  have := (c.comp ((pb_cont (l.get i).2).sub (continuous_const (y := GoT.pb a (l.get i).2)))).tendsto a
  simpa using this

/-- The letters of `l` are rotated, those of `k` have fixed labels. -/
theorem turn_cont (hL : LabelSpaces T) (hR : LabelRotations T) (reg : Regular T K m ν) (hr : Reads ν r) (l : List (T.L × Test)) :
    ∀ k : List (T.L × Test), Continuous fun A : SL2 => r (Finsupp.single ((k.map fun p => (p.1, GoT.pb A p.2)) ++ turn T A l) 1) := by
  induction l with
  | nil => intro k; simpa [Sectors.turn] using fixed_cont reg hr k
  | cons p l ih =>
    intro k
    obtain ⟨n, b, f, cf, e⟩ := rot_sum hL hR p.1
    have q (A : SL2) : r (Finsupp.single ((k.map fun p => (p.1, GoT.pb A p.2)) ++ turn T A (p :: l)) 1) =
        ∑ i, f i A • r (Finsupp.single (((k ++ [(b i, p.2)]).map fun p => (p.1, GoT.pb A p.2)) ++ turn T A l) 1) := by
      have := read_sum reg hr (k.map fun p => (p.1, GoT.pb A p.2)) (turn T A l) (GoT.pb A p.2) Finset.univ (fun i => f i A) b
      rw [← e A] at this
      simpa [Sectors.turn] using this
    simp only [q]
    exact continuous_finset_sum _ fun i _ => (cf i).smul (ih _)

end Recon.StTurn

namespace Recon
open StTurn

theorem wordTurn : WordTurn := by
  intro T hL hR K m ν reg H _ _ _ r hr X
  induction X using Finsupp.induction_linear with
  | zero => simpa using continuous_const
  | add X Y a b => simpa only [map_add] using a.add b
  | single l c =>
    have q (A : SL2) : r (turnC A (Finsupp.single l c)) =
        c • r (Finsupp.single (([] : List (T.L × Test)).map (fun p => (p.1, GoT.pb A p.2)) ++ turn T A l) 1) := by
      rw [← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
      simp [turnC, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    simp only [q]
    exact (turn_cont hL hR reg hr l []).const_smul c

example : WordTurn := wordTurn

end Recon
#print axioms Recon.wordTurn
