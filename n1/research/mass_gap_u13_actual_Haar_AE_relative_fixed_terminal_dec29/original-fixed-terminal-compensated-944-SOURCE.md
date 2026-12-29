# Fixed terminal n in the original magnetic source: common physical scalar

## Exact original order and missing price

MagneticTest/SharedBoxes.lean has
 A.terminal(l)=32*3^A.i*3^l, A.sideA(l,j)=A.terminal(l)*L^(N_j),
 A.fixed(l,j).side=S.n*L^(N_j), same spacing S.a/L^(N_j),
 same beta(l,j) and wave eigenvalues at every level,
 A.comp(l,j)=A.u(l,j)*(S.n/A.terminal(l))^4.
This is a fixed auxiliary PERIOD, not a local patch marginal of the larger
physical torus. Its microscopic side grows with the SAME fine cutoff.
Original A.u is the actual extensive field-independent scalar removed from
the physical history. BareLaw compensates both actual fixed-period marked
and vacuum integrals by exp(-A.comp). BareChain uses the same positive
normalized raw bond chain. JetBounds.available requires original Held and
JointTags, and SharedLimits.Admissible then chooses same diagonal cutoff
and larger periods. OrderedLimits explicitly fixes terminal S,n,K before
both limits. Therefore a tiny but strictly positive terminal n-patch floor
is sufficient for U17 if actual Available holds eventually on those
histories. The difficulty is not a terminal n→∞ lower floor, but uniformity
of the original compensated atTerminal density as microscopic cutoff j→∞
and physical side m=A.terminal(l)→∞ before choosing the limit. One must
not substitute an independently chosen auxiliary offset u_P.

Let U_A(j) denote actual physical extensive scalar after the original
fitted history, U_P(j) the actual independently computed fixed-auxiliary
history extensive scalar using the exact SAME microscopic beta and wave
input and the prescribed schedule. Defining it for proof does not change
A.comp. If
  |U_P(j) − (n/m)^4 U_A(j)| ≤ C_(fixed n)
uniformly over actual l,j, then any exact actual auxiliary density extracted
with exp(-U_P) transfers to original compensation exp(-A.comp) by the
same positive scalar factor for both columns, bounded e^±C. This pays
one key input for Held.exponent and JointTags.chosen: no renormalization
by the auxiliary column partition itself. The existing strict scalar
per-step absolute bound C_L(1+log y_s)*n_s^4 is NOT sufficient after
subtracting the two huge offsets; need per-site difference.

## Actual flat Reset Eq(7): two logarithms do have period cancellation

The exact N=1 overlap_order_normalization_dec26 §3 Eq(7) specifies Reset(7)
with 4 output noise links and (3L^4+1)n_s^4 fine nontree bond count,
flat precision log det and the one paired rectangular Gram log (lambda²
=det Z), plus short c_i. B7's actual original offset strict source retains
these exact quantities. For common shared beta,wave and fixed L, the
explicit radial bond log and chart Jacobian log PER CELL are identical:
they have no period/winding index. For coefficients evaluated at the
actual flat identity input, the flat Hessian and paired Gram are
translation covariant in primitive cell coordinates (the fixed root tree
is chosen in common lifted coordinates). The two flat finite symbols
must be the literal periodic samples of the same lifted block symbol,
with the prescribed color/spin phases; this is the exact kernel condition
in overlap_order_kernels_dec26 §§2–3 and November (8.35)-(8.37), not a
free independent matrix. The original flat paired Gram symbol has
a uniform positive spectral floor and a nonzero analytic strip, as
kernel §3 states, including the actual wave column. The actual flat
precision has uniform positive tree-slice gap from Theorem8.1
(same retained rows) and finite translated stencil, hence same property.

For either finite block symbol M(p) on p∈[-π,π]^4, assume original
uniform bounds gI≤M(p)≤GI on real torus, and holomorphic extension
with bounded derivative on a fixed nonzero strip (L fixed, wave in
actual compact fit). Pick a smaller strip, uniformly, with
||M(p+iq)−M(p)||<g/2. All spectra there lie in Re z>g/2 by numerical
range: for each eigenpair, Re <v,M(p+iq)v>≥g/2||v||². A fixed contour
enclosing all such spectra in Re z>0 then defines analytic principal
matrix log, uniformly bounded: the resolvent bound on contour follows
from positive numerical range and large-circle radius above the uniform
norm. Thus f(p)=tr log M(p) is the actual analytic periodic scalar
with exponential Fourier coefficient decay. For a torus side m_s with
the fixed allowed momentum shift φ (spin/color characters), exactly
  m_s^-4 sum_{k∈{0,...,m_s−1}^4}
      f((2πk+φ)/m_s) = sum_{r∈Z^4} fhat(m_s r) e^{i r·φ}.
Proof: uniform absolute Fourier series and finite geometric root-of-unity
orthogonality. For actual phase read each color/slot block, use the
simultaneous diagonalization in adjoint of the commuting center-lift
holonomies; spin signs ±1 also shift by π. Color phases must be retained,
but all nonzero winding terms have modulus ≤C exp(-c m_s) independent
of those phases. The zero coefficient fhat(0) is *the same* for both
periods (sum internal blocks), hence their per-site log determinant
difference ≤C exp(-c n_s) for n_s=min side. No per-level volume loss.
For paired Gram log lambda use one half exactly; no extra determinant.
This is equivalent to contour Cauchy locality of log in kernels §3.
It also works for the flat precision in its primitive unit cell
tree coordinates including output-vs-fine multiplicity; same fixed
roster dimension per cell. If the two actual wave/β at intermediate
levels differ, use their original scalar log derivative bound first
and the actual common-lift discrepancy rate; this is separate.

For the P magnetic fixed seam, CoverSeam.seam uses constant gamma(wind)
as its flat identity. In adjoint the lifts commute because their cusp
commutator is central, so the actual flat scalar trace is precisely
phase-shifted momentum decomposition. If original primitive gauge rows
are written in a different local tree frame, include its exact unit
determinant/coordinate Jacobian and use same chart. The magnetic reference
epsilon enters the field-dependent action at terminal, not the flat
field-independent Reset log at identity. Thus no assumption that the
two actual curved endpoints differ by a local surgery is needed for this
particular scalar price.

## Remaining short scalar from actual interacting reset

The exact per-site reset c_i includes ordinary connected local scalar
generated with all tags. It cannot be replaced by flat precision log.
If the actual short-root coefficients from two histories agree in a
common lifted chart up to D_{s+1}, and long terms have their original
complete radius weighted summability at rate a, then the previously
formalized literal periodized cover tail bounds their per-root scalar
difference by C_s(D_{s+1}+e^{-c n_s}). This requires actual all-history
common-lift compare including inherited clipped guard owners, not only
stationary matched graph rows. The original overlap_schedule_stationary
§3 Eq(4) pays stationary row difference e^{-n_s^(3/4)} after delay;
this does not pay interacting short scalar by itself. Actual generated
connected histories and fitted input discrepancy remain explicit.

Once that exact remaining per-step c_i bound is supplied, choose
fixed L, n_s=nL^s and require
  |δu_P,s/n_s^4−δu_A,s/m_s^4| ≤ C (1+s)^p exp(-c n_s^a)
for some a,c>0 and fixed p, plus a matching initial pressure at bare
startup or the same bound there. Summing yields
  |U_P−(n/m)^4 U_A| ≤ n^4 C ∑_s L^(4s)(1+s)^p exp(-c(nL^s)^a)
plus initial tail.
This is finite independent of depth and physical larger side:
nL^s eventually dominates any linear polynomial in s after positive
power, so exponent ≤-(s+1)log2 after absorbing 4s logL and p log(1+s).
No assumption that per-step absolute offset is small; extensive zero
winding scalars cancel exactly prior to applying estimates. Positive
factor exp(U_P−A.comp) is common to both actual held columns.

No actual full interacting short scalar comparison or original
Marked.original/Unmarked.original and JointTags.original yet. No
U17 grade or actual strict mass-gap theorem. This is a fixed terminal
pressure-normalization reduction, independent of the optional local
relative determinant comparison.

## Exact original flat precision registration, not a hypothetical arbitrary tag
November PDF page 136 immediately before (11.3) defines A-flat as
truncated Gram with SAME tree tag, empty Sigma, and V≡1. Tree gauge is
only inactive constraint. It explicitly proves determinant independent
of tree tag: on no-hole all p,b rows selected; flat L rows annihilate
root-fixed gradients by (8.36) and d1 d0=0, and root-fixed tangent
coordinate change has absolute counting determinant one (extend by fine
gauge coordinates then eliminate tree edges). Consequently we may choose
one repeated translated tree per physical coarse cell for THIS scalar
determinant only; no choice of tag in the actual interacting term is changed.
All p,b, Q rows retain true original truncated paths. In that reference
periodic tree frame the flat precision is the block Laurent matrix of the
actual translated primitive rows; inactive tree identity completion is
literal. The original (11.3) determinant dimension and (11.4) ratio remain
separate. Theorem8.1/Lemma10.5 provides period-uniform positive bound at
fixed L, and repeated primitive row coefficient symbols have analytic
strip from true truncated finite paths/untruncated weighted rows; if
truncation grows with y use original uniform inherited kernel moments,
not the crude cutoff radius. The periodic mesh values determine the
same flat symbol by actual periodization, with unitary holonomy phases.
If the two flat inherited hessians differ at the two periods, their
actual common-lift stationary input comparison (specialization of
(4) on the gauge and matter path coefficients) is required before
Fourier zero-winding equality. No substitution of a differently cut
or separately chosen precision.

Exact N1 Curved transfer §3 Eq(4), blob c538a7143c6f641ae5ad171ee5424b01d4a746b8,
Z=R P R†, Z'=P R† R P+1−P, free spectra [cL^-2,C] via Ends(4);
uniform resolvent on fixed right-half-plane contour and strip c/L².
Its Eq(6) gives curved resolvent and exact log lambda=(1/2)Tr log Z
including the field-independent constant. For Reset(7) lambda_z(1,1)
use the actual free identity wave columns, with complex continuation
irrelevant to the real positivity history. Actual wave may differ
from unit, within original compact band, so its uniform gap is by
same perturbation argument; P and A comparison must retain actual wave.
The flat scalar branch uses literal same sign convention (reflected
physical original positive equals actual native negative per B7 strict),
not a new particle-hole determinant. This pins the source of the two
flat logarithms to exact original formulas. It still does not pay the
actual interacting short c_i or full selected history.

## Bare initial offset zero difference
N1 overlap_occupied_startup_dec24 Eq(1) explicitly restores
(e^beta w(1))^(6V), using I_N=G_N=0. Both original P and A gauge weights
use same bare beta and same normalized six geometric planes per site
(the P coverSquare is the original signed-seam plaquette read). Thus
the startup extensive scalar is 6*V*(beta+log w(1)), and since
V_P/V_A=(n/m)^4 at the same microscopic depth, its rescaled difference
is exactly zero. This statement is about the extracted constant only;
the actual startup E,K and physical spin source still differ by true
P/A winding/flags and their generated short list must be compared.

Original source already proves stronger conditional result: Pair §2
(see Terminal source map companion) uses actual A.comp directly,
keeps short numerical differences in P regular rows, no P refit
or new selected pressure. Auxiliary U_P is proof-only comparison
of scalar extraction, not a change to original normalization.
Strict exact 2 modules/7 reports prove numeric per-cell offset budget
and common compensation factors, interval and ratio. First offset runs
failed parser and lemma selection; third all reports standard but
warningAsError unnecessary sequence focus. Fourth strict EXIT0.
First same compensated code had metavariable issue due unspecified
proof-only scalar in rw; second explicit uP/comp/I strict EXIT0.
All final logs ordinary axiom list only. No original source gate.
