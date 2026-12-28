# A complete source algebra with the actual thermal denominator

## 1. Domain, inputs and distinction from existing results

All imports in this note are read at exact main SHA
`e071c72aa4c73ff5faa50a160e38365ca1f70cc9`:

* `n1/research/stage25_20261124/source_transfer_theorem.md`, equations
  (4), (8)–(10), (20)–(24): full physical thermal transfer, exact
  coincident source map, same-physical-space Schatten Hölder bound.
* `n1/research/team_20261124/c14/canonical_source_metric_20261125/proof.md`,
  equations (2), (6)–(8): original canonical fields and whole-row costs.
* `n1/research/stage30_20261124/wilson/ward/current_and_ward.md`,
  equations (1)–(4): actual action, charge orientation and clover.
* `n1/research/stage45_curved_20261124/mass/wilson_mass_normalization.md`,
  equations (2), (7): original signed partition and positivity for m>-1.

The local mass-source theorem in
`n1/research/intrinsic_covariance_20261125/local_mass_sources.md` already
provides sharper finite product bounds and a zero-free region for mass
marks. We do not claim that special case as new. Here the additional
statement is a common Banach-algebra bound for arbitrary admitted even
slice composites, including nonlinear composites, and normalized extra
physical words, with explicit collision and derivative rules. The
fixed-depth conditional composite theorem in
`n1/research/stage45_october_curved_composites_20261128/README.md` has a
different conditional denominator; it is not an input to this proof.

Use the unfluxed compact SU(2) Wilson action and one complete adjoint
Majorana field, periodic space and antiperiodic time, on any finite
lattice admitted by the imported thermal transfer. Set mu=1/2592 and
m in [-mu,mu], with any g>0. All original compact links are integrated.
Let E_m denote the original oriented path integral divided by its
actual zero-source vacuum Z_m>0. The canonical field is lambda, with
lambda=sqrt(2 kappa) chi, kappa=1/[2(m+4)]. No field or partition is
renormalized in this note.

Each P_j is an even gauge-invariant Grassmann polynomial at one time
slice. Its bounded continuous coefficient functions may depend on
spatial links on that slice only. Fix an original canonical ordering
and write P_j=sum_A c_jA(U) lambda_A, including a scalar term if present.
Let

    H = sqrt(2/(1-mu)),     b_j = sum_A sup_U |c_jA(U)| H^|A|.       (1)

This is a sufficient majorant, not a new definition of physical field
normalization. Finite sums of spatially smeared polynomials are admitted
with their literal coefficients. Examples are the local scalar mass
M_x=-lambda(x)^T C lambda(x)/2 (the sign for a positive mass shift in
exp(-S)), its powers, and spatial clover bilinears with a fixed spin
matrix, such as lambda^T C gamma_1 gamma_2 ad(F_12) lambda. The latter
uses the original clover and only spatial links; retain its full original
coupling or spacing factors in c_jA. Gauge covariance of ad(F_12) and
invariance of the adjoint inner product make this a physical even
polynomial. Products and sums of these examples are allowed. This is
not an assertion about temporal clovers or the complete Ward defect.

## 2. Whole collisions, then thermal normalization

For any ordered collection of insertions, first multiply all insertions
at a common time in their Grassmann algebra. The coefficient majorant
with weight H is submultiplicative: anticommutation only changes signs
and repeated generators vanish. The imported whole-row estimate gives

    ||widehat(Q_t)|| <= ||Q_t||_H.                              (2)

It applies to each monomial of the complete coincident polynomial,
with the original source map, not to a product of separately mapped
operators. The whole polynomial is gauge invariant and so preserves the
physical Hilbert space. Inserting (2) into physical Schatten Hölder
with the exact thermal gaps yields

    |E_m[P_1 ... P_n]| <= product_j b_j.                        (3)

All gaps sum to N_t. Their Schatten factors multiply to precisely
Tr_physical(T^N_t), which is the same original Z_m up to the common
source-independent canonical scalar. That scalar cancels identically.
There is neither a comparison mass nor Z_abs/Z_m in (3). This argument
keeps gauge holonomies, all physical states and the signed background
Pfaffian, including its zero sets. It does not reinterpret that signed
background law as a positive probability measure.

## 3. The all-degree theorem and normalized quotient

For finitely many labels and commuting sources t_j define the actual
source functional

    F(t) = E_m[exp(sum_j t_j P_j)],       F(0)=1.                (4)

Evenness ensures the source polynomials commute. Nilpotency truncates
positive Grassmann degrees at finite cutoff, while scalar terms may
produce entire ordinary exponentials. All contact powers P_j^r are
kept. For positive radii rho_j (omit zero-radius variables) define the complete absolute Taylor norm
||f||_rho=sum_alpha |[t^alpha]f| rho^alpha and
L=sum_j rho_j b_j. It is a submultiplicative norm. Equation (3) gives

    |[t^alpha]F| <= product_j b_j^alpha_j/alpha_j!,
    ||F||_rho <= exp(L),     ||F-1||_rho <= exp(L)-1.            (5)

These are full coefficient sums, not a finite-degree test. The proof
also works for countably many labels by absolute convergence when
sum rho_j b_j is finite; this only constructs a source sum on each
fixed finite lattice, not a thermodynamic or continuum limit.

If L<log 2, the geometric series in the same complete algebra gives

    ||1/F||_rho <= 1/(2-exp(L)),
    |F(t)| >= 2-exp(L) for |t_j|<=rho_j.                       (6)

Thus the deformed actual vacuum Z_m(t)=Z_m F(t) is nonzero there,
without deleting any physical sector or dividing by a background
Pfaffian. This is a sufficient ball, not an optimal zero location.

Let Q be a finite ordered product of additional gauge-invariant
slice-local polynomials, of either parity, with coefficient budgets
whose product is B. Multiply Q and all source factors at each common
time before applying (2). Its numerator N_Q(t)=E_m[Q exp(sum t_j P_j)]
then satisfies ||N_Q||_rho<=B exp(L). The fully normalized physical
source word R_Q=N_Q/F obeys

    ||R_Q||_rho <= B exp(L)/(2-exp(L)).                        (7)

For positive rho_j and any finite multi-index alpha this also proves

    |partial^alpha R_Q(0)|
       <= alpha! rho^(-alpha) B exp(L)/(2-exp(L)).             (8)

It includes every denominator response, unlike normalizing each
source coefficient separately. A useful stability version is

    ||R_Q-R_Q(0)||_rho
       <= 2B [exp(L)-1]/[2-exp(L)].                           (9)

Indeed subtract N_Q(0)F in the numerator and use both increment
bounds from (5). The logarithm selected by log F(0)=0 also obeys
||log F||_rho<=-log(2-exp(L)), proving an all-order connected
coefficient bound. The identity is the actual log near zero, not an
ansatz for connected diagrams.

These estimates are uniform in spatial volume, temporal length,
gauge coupling and mass in the declared interval whenever L and B
are bounded independently of those parameters. They concern absolute
summability of normalized source coefficients. They do not assert
integrability of absolute background propagator moments in a positive
Pfaffian-reweighted gauge law.

## 4. Explicit budgets and the unresolved physical-resolution step

The local M_x has six coherent pairs with coefficient magnitude one;
the fixed charge convention merely permutes/signs the canonical
coordinates. Thus b(M_x)<=6H^2. For the original local quartic M_x^2,
there are 15 unordered distinct pairs with coefficient 2, hence
b(M_x^2)<=30H^4. A family of literal mass and quartic sources has the
sufficient domain

    6H^2 sum_x rho_x + 30H^4 sum_x sigma_x < log 2.             (10)

The coefficients 6 and 30 retain all colors and spinor components.
In particular M_x^7=0 but M_x^r is nonzero for 1<=r<=6. Replacing
exp(t M_x) by 1+t M_x would remove actual contacts.

For a spatial clover polynomial compute b_j from the exact coefficients;
compactness gives a finite budget because the original 1/8 sum of
four unitary differences has operator norm <=1. No g or lattice-spacing
factor multiplying that polynomial can be discarded to improve (10).

This supplies a concrete family at signed mass, not the full C14
hierarchy. An extensive uniform source costs sum rho_x proportional
to V; its allowed common radius in this estimate shrinks like 1/V.
For a physical mass smear, lambda_phys=a^(-3/2)lambda and the four-volume
measure a^4 give a literal coefficient a f(ax) for each local M_x.
At fixed nonzero smooth support sum_x a|f(ax)| grows as a^(-3), so
(10) does not imply cutoff-uniform physical mass-source control. This
is failure of this majorant, not a lower bound on the actual source
functional and not a counterexample to C14. A blocked physical mean
row or multi-time gauge coefficient lacks the slice representation
required in (2). It needs the additional history/transport suppliers
of #145 and terminal integration of #152 on the same domain.

No claim about an interacting tuned trajectory, complete Ward identities,
all-depth induction or a full hierarchy failure follows from (5)–(10).
