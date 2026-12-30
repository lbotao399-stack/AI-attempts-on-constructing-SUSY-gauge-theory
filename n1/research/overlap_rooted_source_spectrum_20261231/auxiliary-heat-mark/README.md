# Actual first-mark locality: fixed regular-endpoint difference of the native heat source

**Scope.** This is a finite, actual-field supplier for the marked local
Heat comparison in Paper Step18; it is neither a raw total-Fock-vector
estimate nor the RG comparison itself. The earlier reviewed
`auxiliary-local-heat` established a pointwise regular-source bound
with physical matrix labels and `e^{-u/2}`. Here the two endpoints
are actual fields (same lattice, same AP seam, same color/spin chart).
For a one-link mark at coarse root `a`, use the two-leg cost
$$
R_a(A)=\sum_{p,q}e^{s(d(a,p)+d(a,q))}|A_{pq}|,
\qquad s=\texttt{localRate}>0,
$$
not a sum over all possible mark roots. All constants below are
independent of (N), its actual spin/color cardinality already
included in the previous volume bound. 

## Exact mechanisms

- **RootedMarkRows** proves right multiplication by a matrix with
  weighted row budget and left multiplication with weighted column
  budget, plus finite/infinite term summation and invariance under
  the adjoint. Both spatial weights must propagate. These are
  absolute estimates and do not rely on source cancellations.
- **SlackPowerRows** uses the *actual* original Wilson (H) and
  `slack H = 1-H²/256`. The owner's strict finite propagation of (H)
  implies support radius (2k) of `(slack H)^k`. Its actual safe bound
  is `rho=511/512`. Retain genuine power damping 
  `slackRate=exp(-2*sigma)<1` as well as the local spatial rate, i.e.
  row and column costs $\lesssim C_\mathrm{vol}\,\mathrm{slackRate}^k$.
- **ActualFineMarkGeometry** proves the actual hard-two link
  `fermionLinks U` under multiplication at the first fine constituent
  `(fineSite e.1,e.2)`, with *literal periodic representatives*:
  all first roots are odd, second roots have even own coordinate,
  and the first-root map is injective. The selected fine update
  changes only the linked coarse transporter and multiplies it
  from the left. The original (H)'s exact row-local link dependency
  and self-adjointness at both admitted endpoints force its difference
  to vanish outside radius one of the marked coarse root on **both**
  component legs.
- **ActualFineMarkHRoot** sums only this finite ball squared to obtain
  $R_a(\Delta H)\le H_\mathrm{mark}\,\|\Delta H\|$,
  $H_\mathrm{mark}=(12\cdot3^4)^2 e^{2s}$.
  Here `ΔH` is the literal difference after the single fine-link turn.
- **RootedProjectorDiff** uses exact noncommuting insertion
  $$
    A^{k+1}-B^{k+1}=
    \sum_{i=0}^k A^i(A-B)B^{k-i}.
  $$
  This yields $R_a(\Delta (\mathrm{slack}^{k+1}))\le (k+1)C_\mathrm{vol}^2 q^k R_a(\Delta\mathrm{slack})$ with $q<1$.
  Sum the actual owner coefficients (c_k), using explicit
  summability: no differentiability of eigenspaces needed.
- **ActualAbsMark** inserts the one difference in the actual sign
  product (H\,\mathrm{rsEval}(H)/16), in
  `Pi=(1+sign)/2`, and in `abs=H*sign`.
  Thus $R_a(\Delta\Pi)\le C_\Pi R_a(\Delta H)$ and
  $R_a(\Delta |H|)\le C_{|H|} R_a(\Delta H)$.
  Constants are explicitly defined using convergent scalar series.
- **ActualHeatDuhamel** proves the *exact* matrix difference
  $$
  T_U(u)-T_V(u)=-2\int_0^u T_U(t)(|H_U|-|H_V|)T_V(u-t)\,dt
  $$
  for the actual `T_U(u)=exp(-2u|H_U|)`. The noncommuting order
  follows by differentiating (T_U(t)T_V(u-t)), with matrix
  FTC (not a scalar commutative derivative). The integrated rooted
  cost uses actual finite component entry CLMs and triangle
  inequalities for the interval integral. Both endpoints'
  regular-heat row/column bounds give
  $$
  R_a(\Delta T(u))\le 2u C_\mathrm{local}^2 e^{-u/2}
                         R_a(\Delta|H|).
  $$
  In particular no exponent (e^{+c u}), or cardinality of eigenstates,
  appears. This is a legitimate one-mark relative estimate.
  
- **ActualProjectedHeatMark** proves the extra occupied/complement
  projector first mark, not just the heat-exponential mark. For both
  literal projected matrices, write
  $P_U T_U-P_V T_V=P_U(T_U-T_V)+(P_U-P_V)T_V$. Both terms propagate
  their respective root costs. Right multiplication by the actual
  constant $J$ preserves the mark bound up to its previously proved
  cost 12; the actual removal adjoint reverses the order and preserves
  the two-leg root cost. The native matrices are *literally* the
  already identified `linkedCreator` and `linkedRemover`, reindexed
  into the owner's physical component chart on the SAME two fine
  fields. Each difference has budget
  $12H_\mathrm{mark}[2u C_\mathrm{local}^2 C_{|H|} C_\mathrm{pref}
  + C_\Pi C_\mathrm{local}]\,e^{-u/2}\|\Delta H\|$.
  The one-link receiver `literal_fine_tensor_H_mark` has no new chosen
  kernel or arbitrary mark-support assumption.

- **ActualLinkMarkCost** derives a literal displacement bound, not a
  hidden arbitrary input on the one-link change. In the owner's exact
  jump representation, the modified source block has unchanged seam
  sign and color multiplication; `color_comm_cost` and `jump_bound`
  give `||Δhop_i|| ≤ ||Adj(g)-1||`. The actual gamma and grading
  operator norms equal one. The four direction Wilson sum gives the
  conservative, volume-independent `||ΔH|| ≤ 8 ||Adj(g)-1||`.
  Consequently the native tensor bound above depends only on the
  displacement of the literal group element: each is at most
  `8*HMarkConstant*tensorMarkCost(u)*||Adj(g)-1||`.
- **ActualSupportLocalTurn** receives a continuous actual group path
  with identity at its base. The exact original fine `Paper.wilsonFamily`
  has continuous density equal to `wilsonWeight`. A nonzero base
  weight therefore remains nonzero along the actual turn locally in
  parameter, and the same weight's proved `regular` field supplies
  local regularity. This does NOT promote all weakly regular fields
  into an open class or assume strict gap everywhere.

- **ActualFineGroupMarkReceiver** is the final literal receiver
  `literal_fine_group_mark`: the source inputs are actual original
  fine Wilson weights nonzero at the two fine fields; the owner
  regularity theorem is used at each endpoint, then the actual
  displacement and native projected mark results above are composed.
  This is first-mark finite **difference**, not a claim of compiled
  differentiation along the owner's SU2 arc. The remaining exact
  infinitesimal interface is analytic differentiability of the actual
  native source along that arc (owner `Paper.Vary.arc`,
  `Paper.Smooth.hermitian_deriv/projector_deriv` source inspected but
  their larger dependency graph was not rebuilt), followed by the
  difference-quotient limit in this same rooted cost.
  
## Limits and open physical work

The endpoint difference theorem does not assert every interpolation
between the two fields is regular. It supplies a literal fine-link
mark, not an integrated full source derivative, arbitrary higher
marks or derivatives of repair/flag paths. It does not fit the actual
mass/occupied comparison or differentiate the extracted scalar heat factor.
Nor does it lift to all marked word observables, sum
center/dense large-field histories or close Step18 positivity. A
first derivative on an admitted differentiable turn would be
available by dividing the difference by the step size and taking
the derivative limit, with the *same* root norm; this packet does
not simply claim this formal differentiation without a verified
actual path and differentiability theorem. In particular it does
not repair the earlier whole-ket global norm divergence.

## Provenance and replay

Owner Paper PR #1639 at `b7035a5e2169aeff0c66d78e148f1031c4b34e64`;
source main `01a6a06991cdd06a54de250f7fea00e4fda47581`, live overlap
rechecked through `bf1fc8d600f282d089bb75d92d6d8278dd0e27a3`
(#2113–#2115; different stationary-Wick/profile/local-index lanes).
Actual Heat natural-language pin blob
`811a954fedcb13e86aaf8f6061994c41a71e7e8d`.
November donor `986dd35e0c0c930b90b0cd5886fb066ff7126be0`
(see `provenance.py` for each independently checked blob). Lean4.32
Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`, no full umbrella
build. Narrow prior reviewed exact cached source modules, no donor
proof copying required. Owner `Paper.Step01` has its original proof
body byte-identical and only a narrowed import header from previous
replay. `provenance.py` checks exact dependencies and prior source
manifest hashes. `replay.sh` rebuilds each new module in a separate
temporary import root with `--trust=0 -DwarningAsError=true -j1`.
`check_mark.py`: exact rational/formal coefficients, 1,280 ordered
power differences, 1,280 Duhamel coefficients, 640 weighted rooted
product checks, 35,088 fine hard-two geometry checks. Seven deliberate
mutations killed. These finite diagnostics are not Lean analytic
proofs or actual measure-level estimates.
