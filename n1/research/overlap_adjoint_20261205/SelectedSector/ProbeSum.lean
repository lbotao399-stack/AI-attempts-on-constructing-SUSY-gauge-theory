import SelectedSector.WordProbe

/-! An arbitrary finite linear combination of measured compact
responses. No common bound on the number of words or coefficients
is needed. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

variable {H W Λ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [AddCommGroup W] [Module ℂ W] [MeasurableSpace Λ]
    {S : JointSpectrum H} {F : ContinuumFields S.resolution (Bool × W)}
    {C : Common S F Λ} {Q bar : Fin 2 → Module.End ℂ W} {s : W}
    {J : Current Q bar s} {D : Catalogue W} {a : OriginalRealCompactTest}
variable {K : Λ → Type} [∀ l, NormedAddCommGroup (K l)] [∀ l, InnerProductSpace ℂ (K l)]
    [∀ l, CompleteSpace (K l)] {T : ∀ l, JointSpectrum (K l)}
    {G : ∀ l, ContinuumFields (T l).resolution (Bool × W)} {R : Roster C T G}

omit [AddCommGroup W] [Module ℂ W] in
theorem Common.linear (C : Common S F Λ) (Z : Finset ℕ) (c : ℕ → ℂ) (x : ℕ → H) :
    C.rn (∑ i ∈ Z, c i • x i) =ᵐ[C.ν] (fun l => ∑ i ∈ Z, c i * C.rn (x i) l) := by
  have hi (i : ℕ) : Integrable (fun l => c i * C.rn (x i) l) C.ν :=
    (C.integrable (x i)).const_mul _
  apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ (C.integrable _)
    (integrable_finset_sum _ (fun i _ => hi i))
  intro A hA _
  rw [C.read _ A hA,inner_sum,integral_finset_sum _ (fun i _ => (hi i).integrableOn)]
  exact Finset.sum_congr rfl fun i _ => by rw [inner_smul_right,integral_const_mul,C.read _ A hA]

structure ProbeSum (F : ContinuumFields S.resolution (Bool × W)) where
  indices : Finset ℕ
  row : ℕ → WordProbe F
  coeff : ℕ → ℂ

variable (r : ProbeSum F)
    {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    {V : JointSpectrum Y} {E : ContinuumFields V.resolution (Bool × W)}
    (B : Tags E Q bar)

def ProbeSum.vector (w : W) : H :=
  ∑ j ∈ r.indices, r.coeff j • value F ((r.row j).word w)

def ProbeSum.read (B : Tags E Q bar) : W →ₗ[ℂ] ℂ :=
  ∑ j ∈ r.indices, r.coeff j • (r.row j).read B

theorem ProbeSum.vanish {w : W}
    (hz : ∀ (f : OriginalRealCompactTest) p, (E.smear (p,w) f.val).act = 0) :
    r.read B w = 0 := by
  simp only [ProbeSum.read,LinearMap.sum_apply,LinearMap.smul_apply,
    WordProbe.vanish _ B hz,smul_zero,Finset.sum_const_zero]

theorem ProbeSum.transfer (B₁ : ∀ l, Tags (G l) Q bar) (hd : ∀ l, (G l).conjugate = F.conjugate)
    {w : W} (hc : ∀ j, R.contains ((r.row j).word w)) :
    C.rn (r.vector w) =ᵐ[C.ν] (fun l => r.read (B₁ l) w) := by
  have hx := ae_all_iff.2 fun j => (r.row j).transfer B₁ hd (hc j)
  filter_upwards [C.linear r.indices r.coeff (fun j => value F ((r.row j).word w)),hx]
    with l h hl
  refine h.trans ?_
  simp only [ProbeSum.read,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,hl]

#print axioms XuGap.SelectedSector.Common.linear
#print axioms XuGap.SelectedSector.ProbeSum
#print axioms XuGap.SelectedSector.ProbeSum.vector
#print axioms XuGap.SelectedSector.ProbeSum.read
#print axioms XuGap.SelectedSector.ProbeSum.vanish
#print axioms XuGap.SelectedSector.ProbeSum.transfer
end XuGap.SelectedSector
