import TargetReconstruction.Cone.WordKernel
import TargetReconstruction.Cone.WordsStats

namespace TargetReconstruction.Cone.WordEstimate
open Complex MeasureTheory Filter Paper Function
open scoped Topology ContDiff ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
  {k R : ℕ} {u : Fin k → V} {η : Fin k → ℝ → ℝ} {g : Fin k → (Fin 3 → ℝ) → ℝ}
  {t T : ℝ}

open PointModel

lemma parity (h : OddLabels o u) (x : Config k) : Parity o (-1) (pack u x) := by
  obtain ⟨ε,hε,p⟩ := h
  refine ⟨List.ofFn ε, List.forall₂_iff_get.mpr ⟨by simp [pack], ?_⟩, List.prod_ofFn.trans p⟩
  intro i hi hj
  simp only [pack, List.get_ofFn]
  exact hε _

def adj (o : Ops V) (u : Fin k → V) (i : Fin k) := Words.adj o (u i.rev)

lemma parity_adj (h : OddLabels o u) : OddLabels o (adj o u) := by
  obtain ⟨ε,hε,p⟩ := h
  refine ⟨fun i => ε i.rev, fun i => ⟨(hε i.rev).1, ?_⟩, (Equiv.prod_comp Fin.revPerm ε).trans p⟩
  unfold adj
  rw [← Words.adjPar, (hε i.rev).2, map_smulₛₗ]
  rcases (hε i.rev).1 with e | e <;> simp [e]

lemma null_self (G : Points V) (v : V) : IsNull G (v-v) := by
  rw [sub_self]
  intro n i u x _
  exact (G n x).map_coord_zero i (update_self _ _ _)

/-- Project the star labels onto their exact parity before exchanging the words. -/
lemma swap (W : WordsNode) (r : RightAngles o G) (h : OddLabels o u) (x y : Config k)
    (hx : Injective (Fin.append x y)) :
    G _ (Fin.append y x) (Fin.append u (revLabel o u)) =
      -G _ (Fin.append x y) (Fin.append (revLabel o u) u) := by
  have hy : Injective (Fin.append y x) := by
    obtain ⟨a,b,c⟩ := Fin.append_injective_iff.mp hx
    exact Fin.append_injective_iff.mpr ⟨b,a,fun i j => (c j i).symm⟩
  have e := (W V o G r).2.2.2 [] (pack (adj o u) x) (pack u y) [] _ _
    (by simp only [List.nil_append,List.append_nil,PointModel.join,apart_pack,hx])
    (parity (parity_adj h) _) (parity h _)
  simp only [List.nil_append,List.append_nil,PointModel.join,corr_pack, and_self, if_true,neg_one_mul] at e
  refine Eq.trans (Heat.point_congr hy (Fin.append u (adj o u)) _ ?_).symm
    (e.trans (congrArg Neg.neg (Heat.point_congr hx _ _ ?_)))
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.append_left]; exact null_self _ _
    · simp only [Fin.append_right]; exact Words.adjEq r _
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.append_left]; exact Words.adjEq r _
    · simp only [Fin.append_right]; exact null_self _ _

def shiftBy (x : Config k) (a : Space) : Config k := fun i => x i + a

/-- Move the integration variables to fixed support boxes. -/
lemma expansion (G : Points V) (u v : Fin k → V) (η g θ b t) (a c : Space) :
    fcorr G (fmove a (scaled u η g t) ++ fmove c (scaled v θ b t)) =
      ∫ z : X k, wt η g t z.1 * wt θ b t z.2 *
        G _ (Fin.append (shiftBy z.1 a) (shiftBy z.2 c)) (Fin.append u v) := by
  simp only [fmove, scaled, List.map_ofFn, ← List.ofFn_fin_append]
  rw [Heat.fcorr_len G _ List.length_ofFn.symm,
    ← integral_add_right_eq_self _ (Fin.append (fun _ : Fin k => a) (fun _ : Fin k => c)), Smearing.append_integral]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  have eq : (Fin.append z.1 z.2 + Fin.append (fun _ : Fin k => a) (fun _ : Fin k => c)) =
      Fin.append (shiftBy z.1 a) (shiftBy z.2 c) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp only [Pi.add_apply,Fin.append_left,Fin.append_right,shiftBy]
  have cast {m : ℕ} (e : k+k = m) (d : m = k+k) (i : Fin (k+k)) : Fin.cast d (Fin.cast e i) = i := rfl
  dsimp only
  rw [eq]
  simp only [List.get_ofFn,cast,Fin.prod_univ_add,Fin.append_left,Fin.append_right,comp_def,wt,shiftBy,add_sub_cancel_right]
  refine congrArg (_ * ·) (congrArg (G _ _) ?_)
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp only [Fin.append_left,Fin.append_right]

def plus (p : Site R) (s : ℝ) := (s/2) • axis 3 + pos p
def minus (p : Site R) (s : ℝ) := -((s/2) • axis 3) + pos p

lemma expand_term (G : Points V) (u v : Fin k → V) (η g θ b t) (p q : Site R) (s : ℝ) :
    term G (thinWord u η g R t p) (thinWord v θ b R t q) s =
      ∫ z : X k, wt η g t z.1 * wt θ b t z.2 *
        G _ (Fin.append (shiftBy z.1 (plus p s)) (shiftBy z.2 (minus q s))) (Fin.append u v) := by
  rw [term,thin_eq,thin_eq,Heat.move_move,Heat.move_move]
  exact expansion _ _ _ _ _ _ _ _ _ _

end
end TargetReconstruction.Cone.WordEstimate

namespace TargetReconstruction.Cone.WordEstimate
open Complex MeasureTheory Filter Paper Function
open scoped Topology ContDiff ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
  {k R : ℕ} {u : Fin k → V} {η : Fin k → ℝ → ℝ} {g : Fin k → (Fin 3 → ℝ) → ℝ}
  {t T : ℝ}

def weights (η : Fin k → ℝ → ℝ) (g : Fin k → Spatial → ℝ) (t : ℝ) (z : X k) :=
  wt (revTime η) (revSpace g) t z.1 * wt η g t z.2

lemma weight (h : Profiles η g) (ht : 0 < t) (h1 : t ≤ 1) :
    Weight (box (revSpace g)) (box g) (size (revTime η) (revSpace g) * size η g) (weights η g t) := by
  refine ⟨((smooth_wt (revProfiles h) ht).comp contDiff_fst).mul ((smooth_wt h ht).comp contDiff_snd),
    fun z hz => ?_, ?_⟩
  · obtain ⟨a,b⟩ := mul_ne_zero_iff.mp (show weights η g t z ≠ 0 from hz)
    exact ⟨mem (revProfiles h) ht h1 a, mem h ht h1 b⟩
  · simp only [weights, norm_mul]
    exact (integral_prod_mul (μ := volume) (ν := volume)
      (fun x => ‖wt (revTime η) (revSpace g) t x‖) (fun y => ‖wt η g t y‖)).trans
      (congrArg₂ (· * ·) (wt_norm _ _ ht) (wt_norm _ _ ht))

def offset (p : Pair R) := pos p.2 - pos p.1

lemma away {N : ℕ} {p : Pair R} (hp : ¬close N p) : Away N (offset p) := by
  intro s
  by_contra! h
  apply hp
  intro i
  have b := (PiLp.norm_apply_le _ i.castSucc).trans_lt h
  have ne : i.castSucc ≠ 3 := (by decide : ∀ j : Fin 3, j.castSucc ≠ 3) i
  simp [arg, offset, axis, ne,Real.norm_eq_abs] at b
  obtain ⟨l,r⟩ := abs_lt.mp b
  constructor
  · exact_mod_cast (show ((p.1 i).val : ℝ) ≤ (p.2 i).val + (N:ℝ) by linarith)
  · exact_mod_cast (show ((p.2 i).val : ℝ) ≤ (p.1 i).val + (N:ℝ) by linarith)

lemma shifted (p : Pair R) (s : ℝ) (z : X k) :
    Fin.append (shiftBy z.1 (plus p.1 s)) (shiftBy z.2 (minus p.2 s)) =
      fun i => join z (arg (offset p) (-s)) i + plus p.1 s := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [join,shiftBy]
  · simp only [Fin.append_right,join,shiftBy,plus,minus,arg,offset]
    module

variable {N : ℕ} {p : Pair R}

def forward (o : Ops V) (G : Points V) (u : Fin k → V) (η g t) (p : Pair R) :=
  term G (fmirror o (thinWord u η g R t p.1)) (thinWord u η g R t p.2)

lemma to_avg (r : RightAngles o G) (h : Profiles η g) (ht : 0 < t) (h1 : t ≤ 1)
    (sep : ApartAt (box (revSpace g)) (box g) N) (hp : ¬close N p)
    (u : Fin k → V) (s : ℝ) :
    forward o G u η g t p s = avg G (revLabel o u) u (weights η g t) (offset p) (-s) := by
  rw [forward,thin_reflect,expand_term,avg]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  change weights η g t z * _ = _
  by_cases hz : weights η g t z = 0
  · simp [hz,kernel]
  rw [kernel, shifted]
  exact congrArg (_ * ·) (r.translation _ _ _ _ (sep z ((weight h ht h1).2.1 hz) _ (away hp (-s))))

lemma exchanged (W : WordsNode) (r : RightAngles o G) (hu : OddLabels o u)
    (h : Profiles η g) (ht : 0 < t) (h1 : t ≤ 1)
    (sep : ApartAt (box (revSpace g)) (box g) N) (hp : ¬close N p) (s : ℝ) :
    term G (thinWord u η g R t p.2) (fmirror o (thinWord u η g R t p.1)) s =
      -forward o G u η g t p (-s) := by
  rw [forward,thin_reflect,expand_term,expand_term,← integral_neg]
  have sw (f : X k → ℂ) : (∫ z, f z) = ∫ z : X k, f z.swap :=
    (integral_prod_swap (μ := volume) (ν := volume) f).symm
  rw [sw]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [Prod.fst_swap,Prod.snd_swap,
    show plus p.1 (-s) = minus p.1 s by simp [plus,minus,neg_div],
    show minus p.2 (-s) = plus p.2 s by simp [plus,minus,neg_div]]
  rw [mul_comm (wt η g t z.2)]
  change weights η g t z * _ = -(weights η g t z * _)
  by_cases hz : weights η g t z = 0
  · simp [hz]
  have hx : Injective (Fin.append (shiftBy z.1 (minus p.1 s)) (shiftBy z.2 (plus p.2 s))) := by
    have e := shifted p (-s) z
    rw [show plus p.1 (-s) = minus p.1 s by simp [plus,minus,neg_div],
      show minus p.2 (-s) = plus p.2 s by simp [plus,minus,neg_div]] at e
    rw [e]
    exact fun i j he => sep z ((weight h ht h1).2.1 hz) _ (away hp _) (add_right_cancel he)
  rw [swap W r hu _ _ hx,mul_neg]

/-- Distant pairs give the odd part of one smooth correlation at opposite time shifts. -/
lemma distant (W : WordsNode) (r : RightAngles o G) {d : Fin 4 → V →ₗ[ℂ] V}
    (hd : Derives G d) (far : FarBounded G) (hu : OddLabels o u) (h : Profiles η g) :
    Distant fun R t => pair o G (thinWord u η g R t) := by
  have K := compact (revProfiles h)
  have L := compact h
  have iK : ∀ x ∈ box (revSpace g), Injective x := fun _ hx => inj (revProfiles h) hx
  have iL : ∀ y ∈ box g, Injective y := fun _ hy => inj h hy
  obtain ⟨N,sep⟩ := clearance K L iK iL
  refine ⟨N, fun n => ?_⟩
  obtain ⟨C,hC,b⟩ := bounds r hd far K L iK iL sep (revLabel o u) u
    (size (revTime η) (revSpace g) * size η g) n
  refine ⟨C+C,add_nonneg hC hC,fun R t ht h1 p hp => ?_⟩
  let f := avg G (revLabel o u) u (weights η g t) (offset p)
  have e : pair o G (thinWord u η g R t) p = fun s => f (-s) - f s := by
    funext s
    change forward o G u η g t p s + _ = _
    rw [exchanged W r hu h ht h1 sep hp, to_avg r h ht h1 sep hp, to_avg r h ht h1 sep hp, neg_neg]
    rfl
  have cd : ContDiff ℝ ∞ f := smooth_avg r hd K L sep (weight h ht h1) (away hp) _ _
  have cn : ContDiff ℝ ∞ (fun s => f (-s)) := cd.comp contDiff_neg
  have le : ∀ s, ‖iteratedDeriv n f s‖ ≤ C := b _ (weight h ht h1) _ (away hp)
  dsimp only
  rw [e]
  refine ⟨cn.sub cd,fun s => by simp,fun s _ => ?_⟩
  rw [iteratedDeriv_fun_sub (cn.contDiffAt.of_le (order n)) (cd.contDiffAt.of_le (order n)), iteratedDeriv_comp_neg]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  exact add_le_add (le _) (le _)

end
end TargetReconstruction.Cone.WordEstimate

namespace TargetReconstruction.Cone
open WordEstimate

/-- N10. Only nearby lattice pairs contribute to the error in the odd estimate. -/
theorem word_of (W : WordsNode) (P : PowerNode) : WordNode := by
  intro V _ _ o G d r hd far k u η g hu h
  exact assemble o G (thinWord u η g) (nearby P r u h) (distant W r hd far hu h)

end TargetReconstruction.Cone
