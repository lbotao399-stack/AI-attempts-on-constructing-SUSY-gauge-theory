import ActualEvenPhaseReceipts
import ActualSameTagSilver
import YM.CF.Song.Rise
/-! Exact ordinary short-list selection and full same-tag root price from the
actual even Laurel budget. Candidate; not natively replayed. -/
set_option autoImplicit false
noncomputable section
namespace YM.CF.Haro.Charged
open Function Filter Metric Fir Lattice Laurent Next.Free Bloch Finset Lat Stationary Rush Cube Scroll SU Drapes Fir Peaks Dial Paige Brace Vault Fock Tulip Font Spire Nacre Ember Pec
open scoped Topology ContDiff BigOperators InnerProductSpace ComplexConjugate NNReal ENNReal Matrix Matrix.Norms.L2Operator Kronecker MatrixOrder Classical
open YM.CF.Haro YM.CF.Py YM.CF.Scree YM.CF.Scree.EvenSource
variable {n:Side} {P:RG.BudgetPoint} {F:RegBudget n} {h v:ℝ}
lemma evenPress_nonneg (i:Hub n) (T:ℝ) (b:EvenPressB P i (F i) h T)
    (hh:0≤h) : 0≤T :=by
  obtain ⟨B,hB,_,hT⟩ := b.worth
  exact (sum_nonneg fun j _=>mul_nonneg (by unfold tariff; positivity) (hB j)).trans hT

/-- Original root mass dominates unweighted price. Exactly 16 doubled
seats per native site, with no additional site-volume hit. -/
lemma selectedRootPrice (w:EvenIncX Ione.Utrue F P h v) (L:ℕ) (hh:0≤h):
    ∃ T:Hub n→ℝ,(∀ i,EvenPressB P i (F i) h (T i)) ∧
      ∑ i∈treeΘ P L,T i≤Fintype.card (Site n)*(16*v):=by
  obtain ⟨T,g,p⟩ := w.weight
  have nn i:=evenPress_nonneg i (T i) (g i) hh
  have hP:∑ i:Hub n,T i≤∑ i:Hub n,P.mass i.val.2 (T i):=
    sum_le_sum fun i _=>P.loMass _ _ (nn i)
  have hM:∑ i:Hub n,P.mass i.val.2 (T i)=
     ∑ x:Seat n,∑ i:Hub n,if x=i.val.1 then P.mass i.val.2 (T i) else 0:=by
    rw [sum_comm];simp
  have hV:∑ i:Hub n,P.mass i.val.2 (T i)≤Fintype.card (Seat n)*v:=by
    rw [hM]
    exact (sum_le_sum fun x _=>p x).trans_eq (by simp)
  have he:(Fintype.card (Seat n):ℝ)=16*Fintype.card (Site n):=by
    unfold Seat
    simp only [site_card,More,PNat.mul_coe,Nat.cast_pow]
    push_cast
    ring
  refine ⟨T,g,?_⟩
  calc
    ∑ i∈treeΘ P L,T i≤∑ i:Hub n,T i:=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _=>nn i)
    _≤Fintype.card (Seat n)*v:=hP.trans hV
    _=Fintype.card (Site n)*(16*v):=by rw [he];ring
lemma selectedSameSilver (w:EvenIncX Ione.Utrue F P h v) (L:ℕ) (hh:0<h) (b:Bool):
    let S:=treeΘ (X:=n) P L
    let A:=sameStackC F S b
    let I:=loft A
    Reads I (heroP A) ∧ A=love n (Rush.cart n I) ∧
      RailP P.power I ((4:ℝ)^P.power*((2:ℝ)^(P.power+1)*(16*v)/h^2)) ∧
      ∀ x:Single n,rakeV A P.power x≤(2:ℝ)^(P.power+1)*(16*v)/h^2:=by
  obtain ⟨T,g,H⟩:=selectedRootPrice w L hh.le
  exact sameSilver F (treeΘ P L) b (plea n P L) (EvenIncX.cred w _) T
    (fun i _=>g i) hh H
end YM.CF.Haro.Charged
