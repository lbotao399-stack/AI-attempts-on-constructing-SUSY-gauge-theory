# Quantifiers for the zero-mass joint estimates

OpenAI Codex, 2027-01-01. This note fixes choices used in
[orders](orders.md) through [planes](planes.md). It records
the checks suggested by [the review of the earlier rank,
§5](../../research/overlap_adjoint_20261205/overlap_schedule_review_claude_dec26.md).
That review does not assess these proofs.

## 1. Order of choices

Fix the four-axis AP history of common §1. Equality of the
bare coefficient between the two integrations is at each
period and depth separately. It can depend on both. There
are two independent integers at index $j$, the exponent
of the fixed ratio giving $L(j)$ and the mesh exponent
in $Q_s$ of orderstep. Choose the latter after $L(j)$.

For every index take pre-ratio bounds simultaneously for
$J_{s+1}=j$ and $J_s\in\{j-1,j\}$ in range. Use one maximum
including the analogous outgoing bounds at $j+1$ where
specified. Use the pure single-step estimates with the same
order choices, metric and real comparison domains as in
stationary §1, orders §§1–4 and orderstep §§1–2. They concern
the actual stationary row, including the slice determinant.
For the varying differentiability the powers consumed are
$P_s=J_s-2$ at the open endpoint and $R_s=J_s+1$ in the
link directions. This is the adjacent-order use of
[§16.1](https://github.com/yang-mills-group/OpenAI-informal-20261115/blob/6ca21d98b4022263fd7f2a3de5b5913b8495ee02/continuum-yang-mills-theory.pdf#page=194)
with the ordering of choices in [§48](https://github.com/yang-mills-group/OpenAI-informal-20261115/blob/6ca21d98b4022263fd7f2a3de5b5913b8495ee02/continuum-yang-mills-theory.pdf#page=400).
No single ratio is required to handle all orders. Choose
the fixed numerical cover reserves, then the constants of
jets (1) and the bounds $K,B$ in jetmaps §§2–3 and $A$
of jetplanes §2. Require all pre-ratio gains, specifically
$C_j\le L(j)^{1/100}$ for ratio §3 and
$2C_j\le L(j)^{10^{-9}}$ in retained §1. Include ordinary
§1 and the two possible next-index constraints of jetplanes.
Require the divisibility of exponents of common §1. All
these lower bounds are finite at each index.

Choose fixed-ratio constants for the full and reduced orders,
wave tests, cap and slot weights including the ramps and
recovery requirements. Delay as in orderstep §1, including
each required fixed power of the inverse margins and each
fixed list size up to the entering index. This absorption
is only on endpoint, forced and nonlinear costs. A linear
factor repeated at every level uses the actual pre-ratio
gain or the ordered product estimate. The fixed index list
is finite and its delay is possible by lengthening the
previous plateau, and initially by taking the target and
first matching scale sufficiently large. The onsets of
sewing §2 and planes §§1,3 are subsequent restrictions on
the selected depths at each fixed $t_j$. They do not
change the fit.

## 2. Two restrictions of the step

The orderstep expansion used on the heat comparison remains
valid on the trials of jetplanes §2 with the stated larger
allowance $W_s$. To see this use only the absolute connected
sums before the return inequalities. The smallness tests
are the rescaled unmarked hit, the exceptional seed reserve,
and the linear response of the wave and scalar projections.
The first costs at most
$C'_j(1+b+S_y)^{C'_j}2W_{s+1}=o(y^{-1/2})$
by the delay and $W_{s+1}\le 2 y^{-7/8}$. The power here
includes the slot and anchor shifts of orderstep §2.
The heat seed price is paid separately in jetplanes §1.
The clipped scalar hit after extraction is bounded by
$C'_j(1+b_s)^{C'_j} W_s/t_s=o(1)$, and
$C_j W_s/h_{s+1}^2=o(y^{-1/2})$ puts the wave reset
inside the same disk. The mass-pair term is bounded by
$2W_{s+1}/L$ with the transmission removed explicitly.
Thus the connected expansions and their distinguished
bounds hold on these trials without applying the physical
return inequality at the smaller $w_s$. The return and
the new scalar drift use jetplanes (2) and its summed
$D_s$, respectively.

For the ordinary insertions restrict the marks to
$D'=4,P'=2,R'=6$ throughout, acting before the higher
physical operator. At either type of step the projected
ends through two differences use the incoming and outgoing
bounds of orders §2. In jets §3 the Taylor and path powers
can use these reduced orders since $D'\le J_s$ and
$R'\ge D'+1$. The unmarked estimates still have the larger
orders. In particular an additional unmarked vertex pays
the $L^{-j-2}$ bound by orderstep (1) and delay. This
justifies ordinary §1 without differentiating a test at
an order above six. In each comparison the contraction on
two regular slots is $M-P$ of ratio §4. A raw start uses
$M$. The difference is an exponentially localized projection.

## 3. Common convention and remaining scope

All placements use the symmetry averages of jets §2,
including the assignment to one of the incident roots
at each join. The AP signs follow every lifted slot,
polynomial degree and derivative. A shift by one sheet
changes sign once per spinor on that sheet, so the
equivariant root test and its profile transform together.
Use a field only above its own reference in extension
§1, then transport the entire resulting product. At
the end always apply jetlimits (5). Include the actual
reflected upper-corner family of planes, with the same
onsets, in the single-system and separated-halves domains.
The uniform second and higher Haar moments used in sewing
§3 are from births (4) and the skew Gram argument of
births §3. No first-moment bound alone supplies them.

These are D04.2, D07.2 and D10.2 estimates at the selected
massless reference. Their analytic scope does not establish
nontriviality of each physical operator, identify the two
fits of the physical current, give a full sharp spectral
window, or justify transport to a different residual mass.
Those comparisons require separate estimates before a common
positive residual sequence can be used at final assembly.
