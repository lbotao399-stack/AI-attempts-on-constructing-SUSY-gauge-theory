# Actual conditional sector cumulants through four arguments

Operator: Shaoyang Guo. Author: OpenAI ChatGPT (Codex), 2026-11-30 UTC.
Issue #144 (`cliff40-10`, Wilson–Majorana C15); related bare-only PR #160.
Human owner of #144 remains Li Botao; no ownership or acceptance change.
Base and inspected source SHA: `e071c72aa4c73ff5faa50a160e38365ca1f70cc9`.
Branch: `shaoyang-susy-20261201-08`; bounded output: this directory.

**Main partial advance:** [source_endpoint_bound.md](source_endpoint_bound.md)
proves a volume-independent source-endpoint sum for actual posterior mixed
cumulants of the physical Schur/mixed/contact kernels and up to three scores,
including actual rough-sector masses, on the all-compact first-step domain.
Gauge-score summability and W5 support locality remain open.

**Companion diagnostic:** an explicit finite-volume spatial sum for actual normalized
source/score cumulants through four arguments, with joint rough-event masses,
forced-copy multiplicities, and the full output-support price. This is an
extensive bound, **not** volume-uniform spatial summability and not the missing
W5 supplier. It makes the unproved improvement quantitative. No bare halo,
Gaussian warning probability or source-stable chart is used as a premise.

## 1. Exact measure and domain

Use the tagged law of
`n1/research/october_route_20261125/w5_soul_step/conditional_measure/body_gauge/normalized_conditional_gauge_derivatives.md`,
equations (3)--(11), at the base SHA (historical science pin
`a901387556ac578738baa8c5e0c5360bcc865656`). Write

    dmu_V(U,t) = rho_k(U) f_k(U) likelihood(U,t)
                noise_beta(prediction(U,t),V) dU,
    Z(V) = sum_t int dmu_V = rho_(k-1)(V),   dnu_V = dmu_V/Z(V).

All following integrals include the actual tag sum. Assume exactly the
positive-body domain of that source: `rho_k f_k >= 0`, positive finite body
integral, finite lattice and finite complete source prices used below. This
is not a proof that every later signed Wilson trajectory belongs to that
domain. A signed body cannot silently be replaced by its absolute value.
All compact fields (including rough fields), thermal boundary data, original
source weights h,rho, mass and patch parameters are retained. There is no
extra smooth-field, small-curvature or bare-mass specialization.

F is any V-independent complete even source amplitude, with the original
coefficient norm `sum_lambda w_lambda |F_lambda|`. It can be the full Schur,
mixed and contact amplitude, or a coefficientwise component thereof. There
is no assertion here that its physical price is uniformly bounded. An
unmasked scalar independent of U,t,V may be subtracted before a positive-order
response (for example the body 1 of R_k). A source-zero coefficient can
depend on U,t and cannot generally be subtracted. Even a scalar multiplied
by 1_E contributes its scalar times the response of nu_V(E). Explicitly
V-dependent amplitudes require the additional amplitude-derivative terms
in source equation (11); they are not covered by the shorter formulas below.

Let E be any **fixed measurable event in (U,t)**, including an intersection
of actual rough flags. Forced warnings involving auxiliary Gaussian variables
require an independently established enlarged normalized law with this tagged
law as marginal; only then apply the same fixed-V moment argument on that
enlarged space. The derivative formulas additionally require the auxiliary
conditional law given (U,t) to be V-independent, or its extra scores must
be included. Flags depending explicitly on V
must first be frozen, or differentiated with their boundary terms; no hard
flag is differentiated here. Define, coefficientwise when needed,

    M_E(F;V) = (1/Z(V)) int_E |F|_(h,rho) dmu_V.

This is a source-weighted posterior mass, not P(E) times an unproved source
supremum. If |F| <= A, then M_E <= A mu_V(E)/Z(V). A union can be bounded by
its sum of M_E's; an intersection stays a joint integral.

The denominator can also be priced without an unknown posterior normalizer.
Put B0=int rho_k f_k dU>0 and define the incoming tagged probability
`dλ=rho_k f_k likelihood dU/B0`. Since every SU(2) price lies in [0,2],
with c=beta*S.kernel.penalty, N coarse positive bonds and z=penaltyZ(beta),

    z^(-N) exp(-2cN) B0 <= Z(V) <= z^(-N) B0,
    M_E(F;V) <= exp(2cN) int_E |F| dλ.                (Z)

These inequalities hold for every actual prediction and every V; no
Pfaffian factor was removed from λ. They are often exponentially expensive,
but are fully explicit. Finiteness under λ and nu is equivalent at fixed
volume. With q0=λ(R), the sharper event bound is

    q0/[q0+exp(2cN)(1-q0)] <= nu(R)
       <= exp(2cN)q0/[1-q0+exp(2cN)q0].             (Z-event)

To prove it, bound the average noise separately on R and its complement
and form their odds; the ratio of those averages is within
[exp(-2cN),exp(2cN)]. Endpoints q0=0,1 follow directly. This retains
normalization even when a rough sector is not small. The coarse volume
penalty in (Z) is distinct from the spatial-sum and support penalties below.
An improved local tilt comparison needs an additional physical supplier.

## 2. Actual scores and a partition bound

Set c=beta*S.kernel.penalty. For a unit color direction on coarse bond b,
the actual first score is

    s_b = (c/2) Re tr[colorMat(a_b) V_b prediction(U,t)_b^(-1)],
    |s_b| <= c.

Its full support includes the fine prediction footprint and site/bond tags,
as well as b. For an ordered contact indexed by I, the source gives

    s_I = sum_b (c/2) Re tr[
              colorMat(A_last,b)...colorMat(A_first,b) V_b Q_b^(-1)],
    |s_I| <= c sum_b product_(i in I) ||A_i,b||.

Matrix order is unchanged. Let r=1,2,3,4 and let T_1,...,T_(r-1) be any
bounded scalar scores, including these mixed contacts, with |T_j|<=L_j.
Then, in the actual law,

    |cum_nu(1_E F,T_1,...,T_(r-1))|_(h,rho)
        <= C_r M_E(F;V) product_j L_j,              (A)
    (C_1,C_2,C_3,C_4) = (1,2,6,26).

Proof: use the exact signed set-partition definition of the cumulant. In
every partition pi there is one block containing F. Its norm is bounded
by M_E times the score envelopes belonging to that block. Each other
moment is bounded by the product of its score envelopes, since nu is a
probability. Sum the absolute partition coefficients (|pi|-1)!:
`C_r=sum_(k=1)^r S(r,k)(k-1)!`. No independence assumption occurs. The same
argument applies coefficient by coefficient before summing original weights.
It requires only L1 integrability of F, not an essential supremum or powers
of F. This distinction matters near small Pfaffian bodies.

A more detailed joint-event version is available when all r amplitudes
G_i are bounded by a_i and carry events E_i:

    |cum_nu(1_E1 G_1,...,1_Er G_r)|
    <= product_i a_i * sum_pi (|pi|-1)! product_(B in pi) p_B,       (B)
    p_B = mu_V(intersection_(i in B) E_i)/Z(V).

Each p_B has its own true denominator, so a k-block term contains Z^(-k).
For complete even amplitudes use submultiplicativity and bounded complete
norms. Equation (B) retains correlated joint events within each moment;
replacing p_B by a product of singleton probabilities is invalid.

## 3. Spatial, support and polynomial-direction prices

Let Lambda be the full finite coarse lattice, N its positive bond count,
D=max_b sep(b.origin,o), p=BudgetPoint.power, and

    w_b=(1+sep(b.origin,o))^p,   W=sum_b w_b <= N(1+D)^p.

Let X contain both F's complete assigned input support and E's full read footprint; let P_b include the actual
prediction read and tags (source Reach radius predReach+1). For every tuple
choose a deterministic connected set Y subset Lambda containing X and all P_b and bond
origins; if no smaller certified set is available use Lambda. This choice
must be made independently of the values of the integrand. If auxiliary
footprints live on a finer lattice, first use the source's actual coarse
support assignment. Define H=coverNumber(B,Lambda) and a>=0. Monotonicity
of coverNumber and (A) give the concrete rooted spatial sum

    sum_(b1,...,b_(r-1)) exp(a coverNumber(B,Y)) product_j w_bj
         |cum_nu(1_E F,s_b1,...,s_b_(r-1))|_(h,rho)
    <= exp(a H) C_r c^(r-1) M_E(F;V) W^(r-1),           (C)

for 1<=r<=4, including repeated bonds. This is a proved finite-volume
sum on the actual measure, with all dependence visible. At r=4 its
explicit bound is `26 exp(aH)c^3 M_E N^3(1+D)^(3p)`.
**No uniform tail or infinite-volume convergence follows.**

The expectation generally depends on every V_b even if X and P_b are
local. Thus (C)'s input-tuple support weight is not a local output
activity decomposition. A safe output coefficient assignment is the
whole Lambda, and its actual W5 support price is exp(aH), as displayed.
There is no conversion of a fictitious local origin bound to a Hit norm.
For a family F_x a root/Hit sum also requires the actual sum of M_E(F_x)
over its roots; no anchor-count factor has been suppressed.

For the original dirBound, ||A_i,b||<=threshold*w_b. Contact terms are
bounded by `c threshold^|I| W_|I|`, where W_j=sum_b w_b^j. Combining the
same-measure response identity with (A), for m=1,2,3,

    |leftDerivs E_nu[1_E F]| <= M_E threshold^m P_m,
    P_1 = 2 c W_1,
    P_2 = 2 c W_2 + 6 c^2 W_1^2,
    P_3 = 2 c W_3 + 18 c^2 W_1 W_2 + 26 c^3 W_1^3.     (D)

These are respectively two-, up-to-three-, and up-to-four-argument
cumulants. The first term in P_2/P_3 is the same-bond nonlinear score
contact, not a missing factorial. The three partitions of type (2,1)
give 18. An explicit full-support jet price through m=3 is

    exp(aH) sum_lambda w_lambda sup_(V in Healthy(Lambda))
      M_E(F_lambda;V) * [1+sum_(m=1)^3 threshold^m P_m/m!].

The coefficient sum remains outside the Healthy supremum; the price may
be infinite unless the displayed supremum is finite. No common analytic
radius for unrestricted polynomially growing directions is inferred.

## 4. Forced restoration and the cost of deleting the rough sector

If an independently established exact restoration writes an amplitude as
`F_rest=sum_q eps_q 1_Eq F_q` (eps_q real/complex), multilinearity and (C)
apply with

    M_rest = sum_q |eps_q| M_Eq(F_q;V).

Every E_q read footprint is included in the corresponding assigned support.
Repeated copies are counted with their full multiplicity; joint events
remain joint. This statement proves an estimate for any such identity,
not the identity itself nor convergence of an infinite copy family. For
an infinite family require the displayed sum finite, then dominated
convergence proves the extension. It does not assert W5's forced tree
budgets (task-10 README (29)). A Gaussian warning estimate is usable only
after its comparison to these actual source-weighted masses is proved.

A separate diagnostic quantifies renormalizing away rough configurations.
Let R be a fixed event, q=nu(R)<1, and nu_H=1_(R^c)nu/(1-q). For bounded
G_i with |G_i|<=a_i,

    |cum_nu(G_1,...,G_r)-cum_nuH(G_1,...,G_r)|
      <= 2 q D_r product_i a_i,
    (D_1,D_2,D_3,D_4)=(1,3,13,75).                     (E)

Indeed nu=(1-q)nu_H+q nu_R gives a moment difference at most
2q product a_i (q=0 separately). Telescope a product of k normalized
moments: at most 2q k product a_i. Summing gives
D_r=sum_k S(r,k)k!. This derivation keeps the healthy denominator
Z_H=(1-q)Z; it is not legitimate to identify mu restricted to H divided
by Z with nu_H. Applying the spatial sum adds exp(aH) W^(r-1).
Even if a healthy-sector theorem were supplied, this generic rough-error
bound pays q W^(r-1) exp(aH), not merely q. A useful uniform upgrade must
bound the spatially resolved, source-weighted joint sector masses or
prove cancellations, instead of declaring the rough fraction small.

## 5. Checks, negative controls and remaining gap

`verify.py` uses exact rational arithmetic. It independently obtains
cumulants from a truncated logarithm of a normalized generating function
and compares the set-partition expression; checks (A),(B),(E) through
four arguments; and reconstructs the ordered-contact coefficients in (D).
The finite mixture is an algebraic test, not a numerical integration of
the physical SU(2)/Majorana law. The analytic inequalities above apply
to that law on the explicitly stated positive-body domain.

Negative controls retain: missing denominator; correlated event
intersections; rough-sector re-normalization; lost contact; and the
long-range volume factor. A globally shared Bernoulli(p) flag gives
cov=p(1-p) and kappa4=p(1-p)(1-6p(1-p)) for any bonds, hence unweighted
rooted sums N*p(1-p) and N^3*|kappa4|. This **is not an original-trajectory
counterexample**; it only falsifies removal of the volume factor using
probability/positivity alone. The checks explicitly label it that way.

Open: actual source-weighted posterior masses along the interacting
trajectory; signed-body extension with a physical noncancellation bound;
spatial decay replacing W^3 exp(aH); source-stable representation and
forced tree invoices; volume-independent strict margin for W5 (41).
This packet does not meet #144's full acceptance, prove an original-model
counterexample to it, or establish fourth-order *gauge derivatives* (the
four is the number of cumulant arguments). No Lean declarations or build,
no external human review, and no scoring or registry changes.

Reproduction: `python3 -I -B n1/research/cliff40_20261126/10/shaoyang_actual_sector_bounds/verify.py`.
See `replay.txt` for actual output and `review.md` for separate AI review.
Historical W5 exact pin: `8014eea95b68db9e201be6f1b2e8929e86e68a15`,
`.../w5_soul_step/gauge/complete_grassmann_cluster_bounds.md`.
