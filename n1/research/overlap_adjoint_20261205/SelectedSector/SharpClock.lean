import SelectedSector.FiniteClock

/-! The cofinal finite scalar criterion is sharp. Its converse
actually gives eventual inequalities at each nested limit for
positive slack. No coefficient estimate at a moving word is used. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {ι : Type} {F : ContinuumFields S.resolution ι}
variable {D K : Type*} {p : Filter D} {c : D → Filter K}
    {f : D → K → List (ActualGroundAtom F) → ℂ}
    (r : ℕ → List (ActualGroundAtom F))
    {m n : ℕ} (d : TimeWeights m (1+(n:ℝ))) (q : PolynomialWords F)

theorem OrderedLimit.above {u : D → K → ℂ} {z : ℂ} (h : OrderedLimit p c u z)
    {b : ℝ} (w : b < z.re) : ∀ᶠ d in p, ∀ᶠ t in c d, b < (u d t).re := by
  obtain ⟨a,ha,ta⟩ := h
  filter_upwards [ha,(Complex.continuous_re.continuousAt.tendsto.comp ta).eventually (lt_mem_nhds w)]
    with d hd he
  exact (Complex.continuous_re.continuousAt.tendsto.comp hd).eventually (lt_mem_nhds he)

omit [CompleteSpace H] in
theorem Entrywise.block {g u : D → K → ℕ → ℕ → ℂ}
    {a : ℕ → H} {T : H →L[ℂ] H} (h : Entrywise p c a T u) (k : Entrywise p c a 1 g)
    (b : ℝ) (x y : ℕ →₀ ℂ) :
    ∃ z : ℂ, z.re = blockForm T b (Finsupp.linearCombination ℂ a x)
      (Finsupp.linearCombination ℂ a y) ∧
      OrderedLimit p c (fun D t => finiteBlock (g D t) (u D t) b x y) z := by
  have hl := (((k.matrix x x).add (k.matrix y y)).scale b).sub ((h.matrix x y).scale 2)
  refine ⟨_,?_,hl⟩
  have hr (z : H) : (⟪z,z⟫_ℂ).re = ‖z‖^2 := inner_self_eq_norm_sq (𝕜:=ℂ) z
  simp only [blockForm,ContinuousLinearMap.one_apply,Complex.sub_re,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,Complex.add_re,Complex.re_ofNat,Complex.im_ofNat,
    zero_mul,sub_zero,hr]

theorem WordLimits.exact [p.NeBot] [∀ d, (c d).NeBot] (h : WordLimits F p c f)
    (hd : Dense (↑(Submodule.span ℂ (range fun i => value F (r i))) : Set H))
    (t : Translates S F) (hv : S.cut 0 F.vacuum = F.vacuum)
    {A : CoreField S.resolution.smooth} (v : exactWords q A) {b : ℝ} (hb : 0 < b) :
    ClockPositive p c f r d q b ↔ ‖S.dampedCut m (A.corner physicalUnit) n‖ ≤ b := by
  refine ⟨h.cut r d q hd t hv v hb,fun hn x y ε hε => ?_⟩
  let g := fun (i j k l : ℕ) => ⟪(d.word (r k) i:H),(A.act (d.word (r l) j):H)⟫_ℂ
  have he : Entrywise atTop (fun _ => atTop) (fun i => value F (r i))
      (S.dampedCut m (A.corner physicalUnit) n) g := fun k l => d.entry A _ _ t hv
  let gram := fun (_ _ k l : ℕ) => ⟪value F (r k),value F (r l)⟫_ℂ
  have hG : Entrywise atTop (fun _ => atTop) (fun i => value F (r i)) 1 gram :=
    fun k l => ⟨_,Eventually.of_forall fun _ => tendsto_const_nhds,tendsto_const_nhds⟩
  obtain ⟨z,hz,hl⟩ := he.block hG b x y
  have ht := hl.above ((neg_lt_zero.mpr hε).trans_le (hz.symm ▸ panel_positive hn _ _))
  apply ht.frequently.mono
  intro i hi
  apply hi.frequently.mono
  intro j hj
  exact ((h.block r d q i j b x y v).above hj).frequently.mono
    fun a ha => ha.frequently.mono fun _ hu => hu.le

#print axioms XuGap.SelectedSector.OrderedLimit.above
#print axioms XuGap.SelectedSector.Entrywise.block
#print axioms XuGap.SelectedSector.WordLimits.exact
end XuGap.SelectedSector
