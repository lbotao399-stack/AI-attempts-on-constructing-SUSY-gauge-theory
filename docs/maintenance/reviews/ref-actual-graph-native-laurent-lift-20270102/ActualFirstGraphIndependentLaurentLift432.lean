import ActualPhysicalLaurentExteriorLift432

/-! Exact graph specialization of the existing actual physical
Laurent exterior lift. Gauge groups are independent; the final
group is a passive endpoint displacement. Source candidate until
strict native replay; the analytic Ward/summability proof is separate. -/
noncomputable section
namespace Step17Source.Occupied.Marked

abbrev ActualFirstGraphLaurent432 (m : ℕ) :=
  ActualStationaryLaurentExponent432 (m+1) → (Fin m → Finset (Fin 4)) → ℝ

/-- Keep every other numbered curvature/exterior group and the
passive endpoint displacement intact. -/
def actualFirstGraphLiftSlot432 {m : ℕ} (s : Fin m)
    (C : ActualFirstGraphLaurent432 m) : ActualFirstGraphLaurent432 m :=
  fun n S =>
    actualPhysicalLaurentLift432 s.castSucc
      (fun a T => C a (Function.update S s T)) n (S s)

def actualFirstGraphContractSlot432 {m : ℕ} (s : Fin m)
    (C : ActualFirstGraphLaurent432 m) : ActualFirstGraphLaurent432 m :=
  fun n S =>
    actualPhysicalLaurentContract432 s.castSucc
      (fun a T => C a (Function.update S s T)) n (S s)

def actualFirstGraphLiftOne432 (C : ActualFirstGraphLaurent432 1) :
    ActualFirstGraphLaurent432 1 :=
  actualFirstGraphLiftSlot432 0 C

def actualFirstGraphLiftTwo432 (C : ActualFirstGraphLaurent432 2) :
    ActualFirstGraphLaurent432 2 :=
  actualFirstGraphLiftSlot432 1 (actualFirstGraphLiftSlot432 0 C)

/-- Every original pre-sum lift key leaves the passive endpoint
group untouched, not merely after the numeric sum. -/
theorem actualFirstGraphLiftPassiveEndpoint432 {m : ℕ} (s : Fin m)
    (p : ActualPhysicalLaurentLiftKey432 (m+1) s.castSucc) (r : Fin 4) :
    actualPhysicalLaurentLiftExponent432 s.castSucc p (Fin.last m,r) =
      p.2.2.1 (Fin.last m,r) := by
  exact actualPhysicalLaurentLiftOtherGroup432 s.castSucc (Fin.last m)
    (Ne.symm (Fin.ne_of_lt s.castSucc_lt_last)) p r

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstGraphLiftPassiveEndpoint432
