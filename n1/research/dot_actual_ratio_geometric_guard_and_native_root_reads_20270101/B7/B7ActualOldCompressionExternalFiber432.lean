import B7ActualOldHistoryCellExternalFiber432

/-! Actual compression split and dependent endpoint-fiber geometry.
The fine/coarse summand remains in the geometry. Intermediate
compression plus/minus subtype and full spin are NOT summed anew.
Source-only; no numerical coefficient equality across spin. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
noncomputable section
namespace ActualOldColorPathExternalFiber432
variable {I J K I' J' X Y Z X' Y' Read:Type}

/-- Literal dependent reindex of the same color bank. -/
def pullBank (A:ActualCountableColorPath I J Read)(f:I'→I)(g:J'→J):
    ActualCountableColorPath I' J' Read where
  Path i j:=A.Path (f i) (g j)
  coeff i j:=A.coeff (f i) (g j)
  lift i j:=A.lift (f i) (g j)
  reads i j:=A.reads (f i) (g j)
  weight i j:=A.weight (f i) (g j)
  weight_nonneg i j:=A.weight_nonneg (f i) (g j)

def pull {A:ActualCountableColorPath I J Read}{l:I→X}{m:J→Y}
    (a:ActualOldColorPathExternalFiber432 A l m)(f:I'→I)(g:J'→J):
    ActualOldColorPathExternalFiber432 (pullBank A f g) (l∘f) (m∘g) where
  shape i i' j j' hi hj:=a.shape (f i) (f i') (g j) (g j') hi hj
  sameRead i i' j j' hi hj p:=a.sameRead (f i) (f i') (g j) (g j') hi hj p
  sameLift i i' j j' hi hj p:=a.sameLift (f i) (f i') (g j) (g j') hi hj p
  sameWeight i i' j j' hi hj p:=a.sameWeight (f i) (f i') (g j) (g j') hi hj p

def row {A:ActualCountableColorPath I K Read}{B:ActualCountableColorPath J K Read}
    {l:I→X}{m:J→Y}{n:K→Z}
    (a:ActualOldColorPathExternalFiber432 A l n)
    (b:ActualOldColorPathExternalFiber432 B m n):
    ActualOldColorPathExternalFiber432 (A.row B) (Sum.map l m) n where
  shape i i' j j' hi hj:=by
    cases i with
    | inl i=>
      cases i' with
      | inl i'=>exact a.shape i i' j j' (Sum.inl.inj hi) hj
      | inr i'=>cases hi
    | inr i=>
      cases i' with
      | inl i'=>cases hi
      | inr i'=>exact b.shape i i' j j' (Sum.inr.inj hi) hj
  sameRead i i' j j' hi hj p:=by
    cases i <;> cases i' <;>
      first | exact a.sameRead _ _ _ _ (Sum.inl.inj hi) hj p
            | exact b.sameRead _ _ _ _ (Sum.inr.inj hi) hj p
            | cases hi
  sameLift i i' j j' hi hj p:=by
    cases i <;> cases i' <;>
      first | exact a.sameLift _ _ _ _ (Sum.inl.inj hi) hj p
            | exact b.sameLift _ _ _ _ (Sum.inr.inj hi) hj p
            | cases hi
  sameWeight i i' j j' hi hj p:=by
    cases i <;> cases i' <;>
      first | exact a.sameWeight _ _ _ _ (Sum.inl.inj hi) hj p
            | exact b.sameWeight _ _ _ _ (Sum.inr.inj hi) hj p
            | cases hi

def col {A:ActualCountableColorPath I J Read}{B:ActualCountableColorPath I K Read}
    {l:I→X}{m:J→Y}{n:K→Z}
    (a:ActualOldColorPathExternalFiber432 A l m)
    (b:ActualOldColorPathExternalFiber432 B l n):
    ActualOldColorPathExternalFiber432 (A.col B) l (Sum.map m n) where
  shape i i' j j' hi hj:=by
    cases j with
    | inl j=>
      cases j' with
      | inl j'=>exact a.shape i i' j j' hi (Sum.inl.inj hj)
      | inr j'=>cases hj
    | inr j=>
      cases j' with
      | inl j'=>cases hj
      | inr j'=>exact b.shape i i' j j' hi (Sum.inr.inj hj)
  sameRead i i' j j' hi hj p:=by
    cases j <;> cases j' <;>
      first | exact a.sameRead _ _ _ _ hi (Sum.inl.inj hj) p
            | exact b.sameRead _ _ _ _ hi (Sum.inr.inj hj) p
            | cases hj
  sameLift i i' j j' hi hj p:=by
    cases j <;> cases j' <;>
      first | exact a.sameLift _ _ _ _ hi (Sum.inl.inj hj) p
            | exact b.sameLift _ _ _ _ hi (Sum.inr.inj hj) p
            | cases hj
  sameWeight i i' j j' hi hj p:=by
    cases j <;> cases j' <;>
      first | exact a.sameWeight _ _ _ _ hi (Sum.inl.inj hj) p
            | exact b.sameWeight _ _ _ _ hi (Sum.inr.inj hj) p
            | cases hj

end ActualOldColorPathExternalFiber432

variable {N M:ℕ+}{Read:Type}
local notation "Fiber"=>ActualOldColorPathExternalFiber432
local notation "P"=>actualOldCompressionPhysicalEndpoint432

def actualOldColorAFExternal432
    {S:ActualCountableColorPath (SpinSite N) (SpinSite M) Read}
    (a:Fiber S Prod.fst Prod.fst)(z:ℂ):
    Fiber (actualColorAF S z) P Prod.fst:=by
  let F:ActualCountableColorPath (SpinSite N) (SpinSite N) Read:=ActualCountableColorPath.one
  let hF:Fiber F Prod.fst Prod.fst:=ActualOldColorPathExternalFiber432.one _
  let hP:=hF.pull (fun i:SpinFinePlus N=>i.val) id
  let hM:=(a.adj.scale (Complex.exp (z/2))).pull
    (fun i:SpinCoarseMinus M=>i.val) id
  exact hP.row hM

def actualOldColorAGExternal432
    {S:ActualCountableColorPath (SpinSite N) (SpinSite M) Read}
    (a:Fiber S Prod.fst Prod.fst)(z:ℂ):
    Fiber (actualColorAG S z) P Prod.fst:=by
  let G:ActualCountableColorPath (SpinSite M) (SpinSite M) Read:=ActualCountableColorPath.one
  let hG:Fiber G Prod.fst Prod.fst:=ActualOldColorPathExternalFiber432.one _
  let hP:=(a.scale (Complex.exp (z/2))).pull (fun i:SpinFinePlus N=>i.val) id
  let hM:=hG.pull (fun i:SpinCoarseMinus M=>i.val) id
  exact hP.row hM

def actualOldColorStationaryCExternal432
    {G A:ActualCountableColorPath (SpinSite N) (SpinSite N) Read}
    (g:Fiber G Prod.fst Prod.fst)(a:Fiber A Prod.fst Prod.fst):
    Fiber (actualColorStationaryC G A) Prod.fst Prod.fst:=
  (((ActualOldColorPathExternalFiber432.one _).add (a.scale (-1))).mul g).mul a

def actualOldColorGramExternal432
    {S:ActualCountableColorPath (SpinSite N) (SpinSite M) Read}
    {Q B:ActualCountableColorPath (SpinSite N) (SpinSite N) Read}
    {H:ActualCountableColorPath (SpinSite M) (SpinSite M) Read}
    (s:Fiber S Prod.fst Prod.fst)(q:Fiber Q Prod.fst Prod.fst)
    (b:Fiber B Prod.fst Prod.fst)(h:Fiber H Prod.fst Prod.fst)(z:ℂ):
    Fiber (actualColorGram S Q B H z) P P:=
  let rf:=(actualOldColorAFExternal432 s z).mul b
  let rfs:=((actualOldColorAFExternal432 s (star z)).mul b).adj
  let rg:=actualOldColorAGExternal432 s z
  let rgs:=(actualOldColorAGExternal432 s (star z)).adj
  let hc:=(ActualOldColorPathExternalFiber432.one _).add (h.scale (-1))
  ((rf.mul q).mul rfs).add ((rg.mul hc).mul rgs)

def actualOldColorKTExternal432
    {S:ActualCountableColorPath (SpinSite N) (SpinSite M) Read}
    {Q B:ActualCountableColorPath (SpinSite N) (SpinSite N) Read}
    {H:ActualCountableColorPath (SpinSite M) (SpinSite M) Read}
    {Z:ActualCountableColorPath (SpinCompression N M) (SpinCompression N M) Read}
    (s:Fiber S Prod.fst Prod.fst)(q:Fiber Q Prod.fst Prod.fst)
    (b:Fiber B Prod.fst Prod.fst)(h:Fiber H Prod.fst Prod.fst)
    (z0:Fiber Z P P)(z:ℂ):
    Fiber (actualColorKT S Q B H Z z) (Sum.map Prod.fst Prod.fst) P:=
  let f:=(q.mul ((actualOldColorAFExternal432 s (star z)).mul b).adj).mul z0
  let g:=(((ActualOldColorPathExternalFiber432.one _).add (h.scale (-1))).mul
    (actualOldColorAGExternal432 s (star z)).adj).mul z0
  f.row g

end
end Step17Source.Occupied.Marked
