# A source-endpoint spatial sum in the actual one-step posterior

Operator Shaoyang Guo; author OpenAI ChatGPT (Codex). Base/source SHA
`e071c72aa4c73ff5faa50a160e38365ca1f70cc9`. This supplements README (A)--(E).
It supplies **source-endpoint** summability for actual mixed cumulants,
through four arguments. It does not supply summability in gauge-score
positions or a local gauge-support expansion. Those distinctions are
essential for #144, which remains open.

## 1. Physical domain and imported all-compact estimate

Take the actual first Wilson--Majorana Gaussian-input block W_k=0,
ratio three, centered raw shortest-path Q with coefficient 1/9, all twelve
spin/color coordinates per fine site, thermal seam unchanged, fine periods
divisible by three, and |m|<=1/108. **The gauge integral is not Gaussian**:
nu_V is exactly the tagged normalized law in README §1, including the
physical Pfaffian body f_k, incoming rho_k, all compact gauge configurations,
actual likelihood and prediction, and rho_(k-1)(V). Keep the positive-body
domain stated there. There is no near-identity or bare-halo restriction.
No claim about the non-Gaussian later effective operator is made.

The imported theorem is
`n1/research/october_route_20261125/w2_fermion_block/uniform_block/gap_decay_and_calendar.md`
§§2--3, equations (5),(10), at the exact base SHA. It proves, on **every**
compact field including rough fields,

    M=D_W(m)+Q^T Q, G=M^(-1), ||Q||<=1,
    ||P_X G P_Y|| <= 216 exp(-alpha d(X,Y)),
    alpha=log(1729/1728).                              (1)

X,Y are parent cells, d the periodic nearest-neighbor cell distance, and
P_X projects onto all 81*12=972 fine Majorana coordinates of X. This is the
full all-compact inverse theorem, not PR #160's restricted bare collar.
Its proof uses Re M>=1/108 and the actual eight Wilson hoppings. The
weighted conjugation defect at alpha is 8(exp(alpha)-1)=1/216, half the
gap. Q^T Q is intracell and commutes with the cell multiplier.

The physical source identity (the normalized-conditional source, equations
(23)--(24), same SHA) retains all three quadratic kernels:

    D'=3I-3QGQ^T,   B=sqrt(3)GQ^T,   T=G C^(-1),
    -log E_nu R |_degree2
      = (1/2) chi^T C E_nu[D'] chi
        - eta^T E_nu[B] chi + (1/2) eta^T E_nu[T] eta.  (2)

C is unitary and intracell. All chi/eta spin/color components, original
mixed terms and original-source contacts are retained. This is the whole
quadratic chi/eta projection, with commuting composite sources set to zero;
it is not a result for every commuting-source derivative or higher-degree
interacting amplitude. It does not reset the output to a bare Wilson action.

The actual covariance of each matrix coefficient in (2) with a coarse
score is its first posterior gauge response. More generally, its ordered
responses through order three are the same-law cumulants and contacts
of README (D).

## 2. Mixed cumulants, rough events, and the spatial sum

For K=D',B,T, respectively, (1) gives deterministic envelopes

    k_D(d)=3*1_(X=Y)+648 exp(-alpha d),
    k_B(d)=216 sqrt(3) exp(-alpha d),
    k_T(d)=216 exp(-alpha d).                          (3)

Let E be any fixed measurable actual rough event (or whole space); its
read footprint may be global. Let s_b1,...,s_bp be arbitrary fixed local
unit-color coarse scores, p=0,1,2,3. They may coincide. The actual norm
bound |s_b|<=c=beta*S.kernel.penalty holds on all tags and fields. The
partition proof of README (A), now in the finite matrix operator norm,
gives

    ||cum_nu(1_E K_XY,s_b1,...,s_bp)||
       <= C_(p+1) c^p q_E(V) k_K(d(X,Y)),
    q_E(V)=mu_V(E)/rho_(k-1)(V).                      (4)

The only non-scalar block in every moment is K; hence operator norm
submultiplicativity suffices. No norm of a product of two random inverses
or factorization of gauge variables was used. In particular (4) includes
an actual four-argument connected cumulant of one physical kernel and
three actual scores. The source-weighted mass in README is bounded here
by k_K(d) times the genuine joint posterior event probability; this
additional step is valid because (3) is uniform on rough fields too.

Choose 0<=a<alpha and put

    S4(t)=((1+exp(-t))/(1-exp(-t)))^4,
    L_D(a)=3+648 S4(alpha-a),
    L_B(a)=216 sqrt(3) S4(alpha-a),
    L_T(a)=216 S4(alpha-a).

Then the promised actual-law spatial sum is

    sup_X sum_Y exp(a d(X,Y))
      ||cum_nu(1_E K_XY,s_b1,...,s_bp)||
       <= C_(p+1) c^p q_E(V) L_K(a).                 (5)

**The constants in (5) are independent of the lattice volume.** All V,
rough fields, noncommuting transports and physical Pfaffian weighting
remain in the same expectation. Proof of the sum: choose the nearest
signed representative for each coordinate of each periodic displacement,
with a fixed convention at ties. This injects the torus into Z^4 while
preserving its graph distance. The sum is at most
`product_(j=1)^4 sum_(n in Z) exp(-t|n|)=S4(t)`. Together with (4) this
proves (5). At a=alpha/2, S4(alpha/2) is finite; no finite lattice sampling
is used to prove the bound.

This is an endpoint norm, **not** the October connected-support norm.
The expectation may read every coarse link. Its safe gauge support is
Lambda, including all event/score reads, and costs exp(a_s H) at an
October support exponent a_s>=0, H=coverNumber(B,Lambda). The a in (5)
is a separately chosen endpoint distance exponent; no identification
with a_s or unspent W5 reserve is made.

## 3. Full source-component price and spatial score loss

There are d_chi=12 and d_eta=972 coordinates per cell. For the symmetric
pair sum convention `1/2 sum_(X,Y)` in the quadratic form, a safe sum over
**all** scalar coefficients (not merely a selected spin/color projection)
is bounded by

    L_source(a;h,rho) = (12h)^2 L_D(a)/2
                    + (12h)(972rho) L_B(a)
                    + (972rho)^2 L_T(a)/2.           (6)

Here rho is the unchanged weight per original odd source; commuting tags
are zero in this projection. Each matrix entry is at most its operator
norm. Counting all ordered component pairs and retaining 1/2 bounds the
antisymmetric coefficient collection by triangle inequality, including
coincident cells and the contact. Overcounting repeated exterior indices
only enlarges the bound. Formula (6) uses the original physical dilation
3 and sqrt(3); no field/source rescaling is introduced.

For a rooted ordered pair collection, (5) holds with L_source in place
of L_K and the same C_(p+1)c^p q_E. Unrooted sums add the actual number
of root cells. Coefficientwise Healthy suprema may be taken after the
uniform deterministic bound, with sup_V q_E(V); no interchange of a
coefficient sum and supremum is assumed.

For the full polynomial direction bound, replace the marked factors
C_(p+1)c^p by the contact polynomials P_m in README (D). For m<=3,

    sup_X sum_Y exp(a d(X,Y))
       ||leftDerivs E_nu[1_E K_XY]||
       <= q_E(V) threshold^m P_m L_K(a).             (7)

All ordered mixed contacts are retained. With W_j<=N(1+D)^(pj), (7) is
**not** uniform in the coarse score sum. Assigning the entire output to Lambda requires summing all root cells.
A safe complete-support jet through order three therefore costs

    |Lambda| exp(a_s H) sup_V q_E(V) L_source(a;h,rho)
       * [1+sum_(m=1)^3 threshold^m P_m/m!].         (8)

This states exactly which dependence has been paid and which remains.
Here |Lambda| counts coarse sites. It is false to call (8) a W5 closure:
|Lambda|, N, D and H grow with volume.

For a proved finite restoration sum `sum_j eps_j 1_Ej K^(j)` whose kernels
all have envelope (3), (5)--(8) hold with
`q_E` replaced by `sum_j |eps_j| q_Ej`, with multiplicities intact.
For actual restored amplitudes outside this kernel class use their actual
L1 price in README; (3) cannot simply be assigned to them. Gaussian flags
first require the exact enlarged law. The numerical P_m in (7)--(8) applies
unchanged only if its auxiliary conditional law is V-independent. Otherwise
include and separately price every extra score/contact term; (7)--(8) with
the original P_m is not then asserted.
The sector denominator remains
rho_(k-1)(V); README (Z-event) supplies an explicit, possibly extensive,
incoming-body bound if the actual posterior probability is not available.

## 4. What this advances and what it does not

The first packet alone gives only a generic extensive moment bound.
Equation (5) adds a genuinely volume-independent **source-endpoint** sum
for actual conditioned source/score cumulants and every actual rough event
at the first physical Gaussian-input step. Its proof uses an all-field
operator bound and then the **actual** positive posterior, including its
normalizer. It is neither the unmodified pure-gauge expectation nor a
restricted bare-halo calculation. It is a bounded transfer result, not
a new proof of the imported inverse theorem.

Still missing for the requested full #144 goal: decay in the distance
from the source pair to score marks, joint summability over those marks,
a local complete gauge-support assignment, forced-copy invoice bounds,
non-Gaussian interacting inputs, and level-only smallness sufficient for
W5 (41). The finite negative control in README is only an abstract
counterexample to an unjustified inference, not a counterexample in the
original physical trajectory. No full acceptance or Lean proof is claimed.
