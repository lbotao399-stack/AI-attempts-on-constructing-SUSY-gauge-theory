# Exact input for the coupled integration and the extension of its tests

**31 December 2026 proof-audit erratum (Section 1).** The separate Repair(2) caps for the raw-tree column and repaired-tree reference do not establish the common fine frame required by Curvature §§1–3. Keep the smooth raw column, align the auxiliary compatible reference by the root-fixed relative tree gauge, then re-register the actual changed regions and connected coefficient sums. The [audit and local correction](../actual_raw_repaired_common_frame_audit_20261231/README.md) gives the precise obstruction, scope, and inverse bound. The original formulas and proof history are retained below; the all-history/fitted-source validation is not yet complete.

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C16–C18. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Input [startup](overlap_occupied_startup_dec24.md) through
**6008fb3e0d070bf992f372921fe567bc317a374d**.
The gauge operations below are the ones on pp. 134–159 of
[the November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02).
We call the fine variables $V$, coarse variables $U$, as in its
§119. This interchanges the letters of its Part I.

## 1. Real integrand, with a separate wave parameter

Use the gauge kernel of stationary §1, retaining its actual
choice labels and drawing the new repair variables with their
probability law. At a fine input take
$$
     e^{u_{s+1}-S_{s+1}(V)} E_{P_1}(F)\,v_1,\qquad
                F=e^{R_{s+1}}\mathcal P_{s+1} .
$$
Here $S_{s+1}$ is the gauge action of (7.4) with its
actual running coefficient $\beta$. The field-independent
logarithm $u_{s+1}$ is total, not per site. The two kets
$v_1,v_0$ use [regions §1](overlap_occupied_regions_dec24.md),
including the scalar $I_{s+1}$ and the displacement, at the
independent fine reference $V_*$ and the compatible field
$V_f$ respectively. The output reference at $U_*$ is
$$
          H=P_M(U_*),\qquad v_s=e^{-I_s(U_*)}
                               \bigwedge(1+C_s)\Psi_H .
$$
Here $M$ is the width at level $s$.

One may use [repair (1)](overlap_occupied_repair_dec24.md)
in the tree gauge of the **raw** fine $V$ instead of $V_*$
in the auxiliary column. We fix this version here. Indeed
(2) there is independent of the argument being clipped,
and (3) is unchanged wherever the fine repair is inactive.
The new column is smooth in the raw fine links everywhere,
including at frozen links. The tree maps have finite range
at fixed $L$. This is one choice of auxiliary integration,
used both in the general word and the vacuum. It agrees
with the stationary column on its identity chart.

At the output of the substitution apply the wave multiplier
$e^{zn/2}$ in degree $n$ of the centered polynomial $\Phi$.
In this note $z$ denotes the **wave**, separate from the
inverse coupling. With $A=P_+-1/2$ on coarse slots this is
$$
    e^{z\,\dim G_+/2}\bigwedge e^{-z A},
$$
where $G_+$ is the coarse plus space. Indeed a plus hole
and a minus particle each gain $e^{z/2}$ relative to the
filled plus bra. This implements the replacement $S\mapsto
e^{z/2}S$ in the rectangular substitution, with **both**
columns multiplied by $e^{z/2}$ on analytic continuation.
The bra reading is unchanged on every ket. A word kept at
the output must include the corresponding conversion per
letter, as in chain (4). We use no such change to an
already specified physical test.

Let $\lambda_z,Y_z$ and the word kernels be the rectangular
answers for this substitution with graph $C_{s+1}(V_f)$.
Let $\mathcal W_z(F)$ be the polynomial obtained by evaluating
the incoming word and the changes of regions (1) by that
Wick rule, omitting the common scalar and graph. Use the
same order of all factors. With $p_i,h_j$ the particle and
hole generators of the formal output algebra define
$$
      D_z=\sum_{\substack{i,j\\\mathrm{output\ slots}}}
                     (Y_z-C_s)_{ij}\,p_i h_j .
$$
The displayed sum is the coordinate expression of the
ordered particle–hole matrix. Its evaluation is
$d\Gamma(Y_z-C_s)$, since the two projections already
fix the matrix. These generators and $d\Gamma(C_s)$
commute with every evaluated output polynomial, by the
zero anticommutators of the output excitations. Thus the
following is the exact polynomial multiplier of $v_s$,
before the fine gauge integral:
$$
 \boxed{\displaystyle
  e^{I_s(U_*)-I_{s+1}(V_f)+\log\lambda_z}\,
                    e^{D_z}\mathcal W_z(F).}                         \tag{1}
$$
It is evaluated with $E_H$ and the original factor
$e^{u_{s+1}-S_{s+1}(V)}$ and the normalized gauge kernel.
The logarithm for the compatible pair exists by curved
transfer. At real $z$ in a fixed small interval it is real.
At complex $z$ use the series about zero in rectangular §2
and the analytic inverse series. They have a common disk at
fixed $L$ by the two matrix sums there, independent of volume.
This continuation is from the real formula. In particular
it does not conjugate the complex wave factor in a column.
For a hole use the continued **row** in the removal operator.

For the stationary splitting take out $\log\lambda_0(1,1)$
as a total scalar. In the residual scalar exponent add
$u_{f,s}$ times the actual clipped gauge action per unit
of its coefficient at $U$, including the two classical
corrections. Change the extracted output coupling by
$+u_{f,s}$, with the opposite exponential. The independent
gauge loop row does not change. Thus in the unmasked
stationary comparison the new scalar has zero jet through
degree two up to the thermal error of stationary (1).
The same holds for $D_0$. No masking has been dropped.

## 2. A bounded extension on the separated terms

An expansion of the real integrand in (11.9) deletes
unselected tests. In general the remaining factors need
not arise from an intact sector. In particular it is
insufficient to estimate the rotations only at admissible
intermediate fields. We give the extension for this use.

For a bare single-lattice projection use the grouped
powers in [rotation §2](overlap_occupied_rotation_dec24.md).
At width greater than one start with the transported
involution of bands §3. In its square subtract the identity
using the free convolution. Each summand of the error now
contains a difference of two adjoint transports between
the same lifted endpoints, with a common spin sign.
For total length $d$ use a smooth radial truncation of
this difference in Hilbert–Schmidt norm, unchanged up
to $C\eta(1+d)^2$ and zero from twice that value.
Here $\eta$ can be increased to accommodate both real
caps and is then chosen small enough. The sorting
estimate of curved transfer §2 implies equality to the
original difference on both caps. The absolute value
of every extended difference is bounded by
$2C\eta(1+d)^2$ on all links, and each fixed finite
number of derivatives costs only a fixed length
polynomial at fixed $\eta$. The free exponential
kernel estimates give both matrix sums of the new
error below $1/2$ at a positive rate uniform in width.
Use the binomial series for the inverse square root
with this error. Taking Hermitian and symmetry averages
of the resulting full kernel, if needed, preserves
its value on the caps. The extension has the common
exponential derivative bounds of curved transfer §4.
The graph and the retained scalar use their convergent
curvature rows on any links. None of these extended
matrices is required to be a true projection off the caps.

Use intact tests to designate neighborhoods of the typed
seeds in §11.1. The two fine references agree except
in fixed stencils about these seeds by repair §3:
the defaults of (10.10) bound the fine plaquettes and
bond discrepancies there and the absence of a coarse
flag bounds the coarse plaquettes. Assign all potentially
changed links of a stencil to its seed component with
the $500b$ output halos of §11.1. No plaquette meets
two different groups. A fine reference repair uses
its actual window when near these stencils and otherwise
equals the raw fine field on the intact sector. Keep
this prescription when extending each kernel in the
expansion. The independent coarse repair is a fixed
external argument. Its genuine changes can only occur
in fixed windows about the actual coarse flags.

On the intact sector the changes from the compatible
field to the independently repaired one are exactly
those of regions (1). On separated terms use the same
kernels and ordered integral expansions with the
bounded extensions just proved. A hybrid reads one
of the two specified fields at each inspected link,
with changes only in the designated regions. Start at
$V_f$, change the assigned links to their selected $V_*$
values, and leave unassigned links at $V_f$ in every
hybrid. The incoming $P_1$ kernel itself may use raw
$V$ away from the assigned windows. These prescriptions
must agree at the final field on the intact sector.
Even if
an omitted test would have failed, successive hybrids
still differ **only** on the assigned set. Equal
local terms cancel in their difference. Thus the
comparison estimate, including the ordered simplexes
and the two-list bound of regions §2, survives on
each separate term. No identity between filled states
is needed at a hybrid where a test has been omitted.
The compatible pair for $\lambda_z,Y_z$ and the Wick
kernels still satisfies the cap on every array by
the clipping itself.

Here and below priorities for ordering independent
regions are common tag functions, integrated once.
One may use independent continuous priorities with a
deterministic tie rule on a null set. There is no
sum over their possible orders. The local expansion
of a kernel records each tested change and its selection
window, even for an unchanged edge. If it sees a
different group it meets that group's support.
The order comparison needs priorities only at the
groups it joins. Deriving the site sums in (3) of
regions does not require exponentially many assignments
of sides to the read links: the two endpoint fields
are fixed arguments of the same local function and
the bounds are uniform in either evaluation at each
link. For an assignment depending on a seed position,
use the fixed possible stencil, retaining the actual
test value within the coefficient.

## 3. Joining the integrations

Keep the axial-order slice tree of Part I §7.1 independent
of the auxiliary forest in repair §2. When passing to that
slice, a root-fixing fine gauge $h$ also changes the fine
Haar site frames by $g\mapsto gh^{-1}$. Their conditional
product law is unchanged given the links. Thus the integrated
fine expression has the slice invariance. There is no such
claim with the frame values held unchanged.

For a finite truncation first select the incoming
exceptional list as in (11.1). Its original supports
must be disjoint. Off their union retain the fine
no-flag tests of that formula. Inside each selected
support record the exact assigned set, including all
its negative tests. Each assigned fine flag requires
an incident nondefault fine plaquette, so retain this
incidence also after the defaults are expanded. Keep
the two partitions, all likelihoods and all compulsory
factors of the required product (11.5). The selected
Gaussian mean, covariance and ratio factors are
unchanged. In particular the gauge estimates always
refer to a **common** gauge history.

Treat the incoming regular exponential as its series
with the exponential divisor. Repeated occurrences are
allowed. For a selected coefficient the fine good test
and its full predicate halo are kept as in (11.6).
Tests of a change of variables or of a projection
kernel have the corresponding attachment to their
own letter, send or generator. One can use separate
chart protectors $\chi_{\rm hard}$ at every hard
occurrence, including the link reads of the extended
terms. This is an identity with the broad charts
still in place, since each protector is one on
the corresponding broad support. Insert protectors
only where a hard reading is used, or use their
difference as a tail factor in a smooth term.
They take values in $[0,1]$.

Join supports for the following additional data
before performing the integrations of Lemma 11.1:
* the links, signs, endpoint slots, priorities and
  all paths in (1), and the full sending and
  acceptance data of regions §2;
* the tree records, instruction windows with the
  dependence buffer of repair §1 and their site frames;
* the argument and selection neighborhoods of the
  changed links and of every sector-dependent choice,
  including every Gaussian window in §11.1.

The enlargements for the new fixed stencils cost a
bounded amount in units of $b$ for large $y$. A long
attached path costs its own length as in regions (4).
Use the projection and enlargement in (11.7) also on
all the original incoming supports. Repeated labels,
overlaps, and ordered-kernel reads are retained. An
unselected optional test is not imposed again.

At disjoint enlarged supports the fine Haar arguments
are disjoint, the instruction restrictions jointly
independent, and all Gaussian cross-covariances zero
by the window construction. A selected support that
changes an eligibility, seed, ordering or assignment
decision necessarily meets its recorded query.
The signed slot reduction and the send rules are
componentwise by regions §3. All occupied changes
are even, and the disjoint outputs commute. These
facts prove the two directions of the assembly in
(11.9) with coefficients in the output exterior
algebra. The intertwining uses the common vector
$v_s$ **once** after the component multiplications.
It is not integrated independently inside the components.

For fixed output links the regular gas has the
intersection logarithm (12.14) in this commutative
even algebra when its absolute majorants converge.
A regular cluster excluded by a selected output
component is restored with its negative in the
exponent. Each such occurrence is incident to a
selected support. Joining overlaps again gives the
array with disjoint exceptional supports and the
entire original coverage predicate, as in §12.2.
The coefficient norm with $h$ per slot is
submultiplicative by the exterior product rule.
Only after the Wick sum can it be used for this
logarithm: Wick evaluation on different input
factors before joining them is not multiplicative.

This gives the integrand identities and the needed
extensions. Convergence and smallness at the new
scale still require estimates for the smooth terms
and the integrated clusters.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
