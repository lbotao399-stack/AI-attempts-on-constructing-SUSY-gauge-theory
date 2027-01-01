import OriginalActualInnerOwnerRefinement851
import OriginalActualCompleteFineReserve851

/-! Literal original H2 inner owner closure for the true required
strong physical fine selector witness and actual nonzero ell row
source. Actual typed seed/physical anchor and actual delayed
r/50 path/read geometry, not an artificial full-volume owner. -/
namespace Step17Source.Occupied.Marked
open XuGap.NativeSchwartz XuGap.ActualInnerOwnerRefinement851
  XuGap.ActualCompleteFineReserve851 XuGap.ActualFailedSelectorWitnessPrice851
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualNativeCurvatureChord851
noncomputable section
open scoped BigOperators
variable {Y Seed:Type*}[PseudoMetricSpace Y][Fintype Y][Fintype Seed]
variable (sites:Seed→Finset Y)(r:ℝ)(hr:0≤r)
variable (A:ActualInnerComponent sites r)

/-- Strong physical target in the same inner seed component if its
actual incident seed site is close to the assigned anchor. The
target's signed physical anchor is assigned in H2 as well. -/
theorem actualFirstInnerStrongAnchorClosure432
    (x y: Y)(s:Seed)(q:Y)
    (hx:actualInnerMask sites r A x=true)
    (hq:q∈sites s)(hxy:dist x y≤r/50)(hyq:dist y q≤r/50):
    actualInnerOwner sites r s=A∧actualInnerMask sites r A y=true:=by
  obtain ⟨s0,hs0,q0,hq0,hxq0⟩:=(actualInnerMaskMem sites r A x).mp hx
  have hsame:actualInnerOwner sites r s=actualInnerOwner sites r s0:=by
    by_cases hs:s=s0
    · rw [hs]
    · apply SimpleGraph.ConnectedComponent.eq.mpr
      apply SimpleGraph.Adj.reachable
      exact ⟨hs,q,hq,q0,hq0,by linarith [dist_triangle q y q0,dist_triangle y x q0,
        dist_comm q y,dist_comm y x]⟩
  have howner:=hsame.trans hs0
  exact ⟨howner,(actualInnerMaskMem sites r A y).mpr ⟨s,howner,q,hq,by linarith⟩⟩

variable {n m:ℕ}[NeZero n][NeZero m]{F B C K:Type*}
 [Fintype F][Fintype B][Fintype C][Fintype K][DecidableEq F][DecidableEq C]
variable (X:Input (n:=n)(m:=m)(F:=F)(B:=B)(C:=C)(K:=K))
variable (anchor:F→Y)

def actualFirstInnerFineRows432:Finset F:=
  Finset.univ.filter (fun p=>actualInnerMask sites r A (anchor p)=true)

theorem actualFirstInnerFineRowsMem432(p:F):
    p∈actualFirstInnerFineRows432 sites r A anchor↔actualInnerMask sites r A (anchor p)=true:=by
  simp [actualFirstInnerFineRows432]

theorem actualFirstStrongSelectorWitnessOwner432
    (ht:0<X.t)(hs:0<X.rsel)(hd:∀p q,0≤X.df p q)
    (hSeed:∀q∈S X,∃s:Seed,∃y∈sites s,dist (anchor q) y≤r/50)
    (hDist:∀p q,(p∈ball X.df q (X.rsel*Real.log (chord (X.fineGroup q)/X.t)))→
      q∈S X→dist (anchor p) (anchor q)≤r/50)
    (p:F)(hp:p∈D X)(ha:p∈actualFirstInnerFineRows432 sites r A anchor):
    ∃q∈S X,q∈actualFirstInnerFineRows432 sites r A anchor∧
      p∈ball X.df q (X.rsel*Real.log (chord (X.fineGroup q)/X.t)):=by
  obtain ⟨q,hq,hpq⟩:=failed_has_strong_witness X.t X.rsel ht hs X.df hd
    (fun q=>chord (X.fineGroup q)) p hp
  obtain ⟨s,y,hy,hsy⟩:=hSeed q hq
  have hc:=actualFirstInnerStrongAnchorClosure432 sites r hr A (anchor p) (anchor q) s y
    ((actualFirstInnerFineRowsMem432 sites r A anchor p).mp ha) hy (hDist p q hpq hq) hsy
  exact ⟨q,hq,(actualFirstInnerFineRowsMem432 sites r A anchor q).mpr hc.2,hpq⟩

/-- Original actual nonzero ell path implies the source is within the
true physical delayed read radius, so a strong source cannot lie
outside the same actual inner owner even when the signed sum
cancels on other paths. Weight/price remains an actual row input. -/
theorem actualFirstStrongEllColumnOwnerClosure432
    (hSeed:∀q∈S X,∃s:Seed,∃y∈sites s,dist (anchor q) y≤r/50)
    (hRead:∀(p:F)(a:Fin 3)(q:F×Fin 3),X.ell (p,a) q≠0→dist (anchor p) (anchor q.1)≤r/50)
    (p:F)(ha:p∈actualFirstInnerFineRows432 sites r A anchor)(a:Fin 3)(q:F×Fin 3)
    (hout:q.1∉actualFirstInnerFineRows432 sites r A anchor)
    (hstrong:X.t<chord (X.fineGroup q.1)):
    X.ell (p,a) q=0:=by
  by_contra hn
  have hs:q.1∈S X:=by simp [S,strong,hstrong]
  obtain ⟨s,y,hy,hsy⟩:=hSeed q.1 hs
  have hc:=actualFirstInnerStrongAnchorClosure432 sites r hr A (anchor p) (anchor q.1) s y
    ((actualFirstInnerFineRowsMem432 sites r A anchor p).mp ha) hy (hRead p a q hn) hsy
  exact hout ((actualFirstInnerFineRowsMem432 sites r A anchor q.1).mpr hc.2)

end
end Step17Source.Occupied.Marked
