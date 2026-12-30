import Recon.Stmt.Vacuum
import LatticeDag.Split.Charges.Halves

/-!
# `OuterDecayHalf` from the nodes of `Stmt/Vacuum.lean`

`outerDecayHalf` has as premises only facts that `LatticeDag.Split.part_of_facts` has before its first use of `outer`: the convergence of the ordered words, the facts about the functions, the limit
theories, the rotation by `2π`, the list of names and the leaf `WardBesideHalf`.
-/

noncomputable section
open scoped ComplexConjugate InnerProductSpace
open MeasureTheory Filter Function GoT GoT.Theory LatticeGap LatticeGap.Xi LatticeDag LatticeDag.FieldNodes LatticeDag.Split LatticeDag.Xi LatticeDag.Action LatticeDag.NameList

namespace Recon.Vac

theorem ev_add (T : Theory) (A B : Module.End ℂ T.U.smooth) : ev T (A + B) = ev T A + ev T B := by
  simp [ev, inner_add_right]

theorem ev_sub (T : Theory) (A B : Module.End ℂ T.U.smooth) : ev T (A - B) = ev T A - ev T B := by
  simp [ev, inner_sub_right]

theorem ev_pair (T : Theory) (V W : T.L) (f g : Test) : ev T (T.field V f * T.field W g) = vev T [(V, f), (W, g)] := by
  simp [ev, vev]

/-- The flux of the charge of one theory around one field has vacuum value zero. -/
theorem flux_zero (cv : ChargeVacuum) (ow : OddWord) {T : Theory} (hf : Fields T) (lo : Locality T) (re : Relativity T) (sp : StarPar T) {J Jb : T.L} (q : Charge T J Jb)
    (V : T.L) (g : Test) (hg : HasCompactSupport g) (ρ : ℝ)
    (cst : ∀ W : T.L, ∃ c : ℂ, ∀ (f : Test) (r : ℝ), 2 * ρ + 1 < r → ChargeProfile 1 r f → ev T (T.field J f * T.field W g - T.field (T.par W) g * T.field J f) = c)
    (f : Test) (r : ℝ) (hr : 2 * ρ + 1 < r) (hp : ChargeProfile 1 r f) : ev T (T.field J f * T.field V g - T.field (T.par V) g * T.field J f) = 0 := by
  obtain ⟨a, b, rfl, ha, hb⟩ := Ordered.split_par V
  have e : T.field J f * T.field (a + b) g - T.field (T.par (a + b)) g * T.field J f =
      (T.field J f * T.field a g - T.field a g * T.field J f) + (T.field J f * T.field b g + T.field b g * T.field J f) := by
    rw [map_add T.field, map_add T.par, ha, hb]; ext v; simp; abel
  have h1 : ev T (T.field J f * T.field a g - T.field a g * T.field J f) = 0 := by
    rw [ev_sub, ev_pair, ev_pair, ow T hf re _ (.odd (b := false) q.odd (.even ha .nil)), ow T hf re _ (.even ha (.odd (b := false) q.odd .nil)), sub_zero]
  have h2 : ev T (T.field J f * T.field b g + T.field b g * T.field J f) = 0 := by
    obtain ⟨c, hc⟩ := cst b
    have k (f : Test) (r : ℝ) (hr : 2 * ρ + 1 < r) (hp : ChargeProfile 1 r f) : ev T (T.field J f * T.field b g + T.field b g * T.field J f) = c := by
      rw [← hc f r hr hp, hb]; congr 1; ext v; simp
    have w : wop T [(b, g)] = T.field b g := by simp [wop]
    have c0 : c = 0 := cv T hf lo sp J Jb q [(b, g)] (by simpa using hg) (.odd (b := false) hb .nil) c (2 * ρ + 2) fun f r hr hp => by
      rw [w]; exact k f r (by linarith) hp
    rw [k f r hr hp, c0]
  rw [e, ev_add, h1, h2, add_zero]

section
variable {P : Programme} {E : Euclid P} {R' : Renormalization P.tr} {n : Names}

theorem starPar_of_built {S : Schwinger} {G : Points} {o : Ops} {M : Mixture} (r : RotationClauses G o) (B : Built S G o M) : StarPar M.T := fun V => by
  rw [← star_par_of_built r B V, Xi.par_par]

/-- **The leaf `OuterDecayHalf`.** -/
theorem outerDecayHalf (cv : ChargeVacuum) (ow : OddWord) (fp : FluxOfPair) (wc : WardConserves) (words : Ordered.SeparatedWordsO P R' E) (f : LatticeFacts P E)
    (built : ∀ s, Built s.S (E.G s) (E.o s) (P.limit s)) (star : ∀ s, (E.o s).star = ρ) (pa : ParityIsLattice E) (named : Named P n) (m : Construct.MirrorList n)
    (odd : Energy.OddNames n) (ward : Ordered.WardBesideHalf P R' n) : Ordered.OuterDecayHalf P R' n := by
  intro α s e0 V g hg ε hε
  have B := built s
  have M := Ordered.mirrorAt f star pa m odd s B α
  have ax : Axioms s.S (E.G s) (E.o s) := ⟨f.points s, f.trans s, f.rot s, f.der s, f.refl s, f.bound s⟩
  have oddJ (μ) : (P.limit s).T.par ((P.limit s).read (n.J μ α)) = -(P.limit s).read (n.J μ α) := by rw [← M.par, (odd μ α).1, map_neg]
  have q : Charge (P.limit s).T ((P.limit s).read (n.J 0 α)) ((P.limit s).read (n.Jb 0 α)) := by
    refine ⟨oddJ 0, by rw [← M.par, (odd 0 α).2, map_neg], ?_, fun g f ρ τ r a b c => ?_⟩
    · rw [← M.star, M.cur, map_neg]; simp [sg]
    · rw [(named s).J, (named s).Jb]; exact e0 α 0 α g f ρ τ r a b c
  obtain ⟨F, hF⟩ := Ordered.exists_plateau (g := g) (l := []) ⟨by simpa using hg, by simp⟩
  obtain ⟨ρ, hρ⟩ := WardProof.inDiamond_of_compact g hg
  obtain ⟨p, hp⟩ := exists_profile (max 1 (2 * ρ + 2)) (by positivity)
  have hr : 2 * ρ + 1 < max 1 (2 * ρ + 2) := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have flux (W : (P.limit s).T.L) (p : Test) (r : ℝ) (hr : 2 * ρ + 1 < r) (hp : ChargeProfile 1 r p) :=
    fp s.S (E.G s) (E.o s) (P.limit s) ax B (fun μ => (P.limit s).read (n.J μ α)) oddJ (wc P R' E words f s B _ _ (ward α)) W g p F ρ 1 r hρ hr hp ⟨hF.cpt, hF.one⟩
  have zero : Ordered.limFlux (E := E) s B (fun μ => n.J μ α) V g F [] = 0 := by
    have := flux ((P.limit s).read V) p _ hr hp
    rw [flux_zero cv ow B.fields B.locality B.relativity (starPar_of_built (f.rot s) B) q _ g hg ρ (fun W => ⟨_, fun p r => flux W p r⟩) p _ hr hp] at this
    exact this.symm
  refine ⟨F, hF, ?_⟩
  have t := Ordered.tiny_flux words B (fun μ => n.J μ α) V (l := []) hF ε hε
  simpa only [zero, sub_zero] using t

end

end Recon.Vac
