# Comparable reset recursions and a stopping certificate

Guo Shaoyang / OpenAI Codex (GPT-6), bounded contribution to #148 and #140.
Exact source/base: `e071c72aa4c73ff5faa50a160e38365ca1f70cc9`.
Companion: `../06/shaoyang_higher_jets.md`. Existing human owner unchanged.

## Same-domain comparison

A physical coarse step is k+1 -> k. beta=4/g_a^2 and its reference shell slope
is s=3/pi^2: beta_k=beta_{k+1}-s log L_k+rho_beta,k.
Keep the actual maps mu_k=z_k L_k mu_{k+1}+rho_mu,k and the actual normalization
prescription for z. Neither mu=0 nor extracted bare mass is identified with the
physical Ward root without the task13 supplier. A same-field operator reference
is mandatory; equality of flat Hessians does not compare conditional gauge laws.

For comparison only, reindex successive coarse steps by j=0,...,N. Let
x_j=(beta_j,mu_j,z_j), reference map T_j, reference history
y_{j+1}=T_j(y_j), and actual output x_{j+1}=T_j(x_j)+r_j.
These are identities only after specifying the physical extraction. Suppose both
histories remain in a declared common domain K_j, each line segment needed for
comparison is admitted, and componentwise

 |T_j(x)-T_j(y)| <= A_j |x-y|,   |r_j|<=b_j,   A_j>=0.             (1)

Here b_j includes ALL determinant, interaction, reference-shell, extraction,
source normalization and reset errors, with no unexplained O-symbol. The higher
jet note prices the determinant part; it supplies none of the missing physical
other parts. Then for any admitted finite prefix

 d_0>=|x_0-y_0|, d_{j+1}=A_j d_j+b_j,
 |x_N-y_N| <= (A_{N-1}...A_0)d_0
       + sum_{i=0}^{N-1}(A_{N-1}...A_{i+1})b_i.                 (2)

Empty products are I. Induction proves (2) without a global trajectory
assumption. In the mass row the same-unit product estimate explicitly pays
L_j*(z_max*|delta mu|+mu_max*|delta z|), plus differences of the additive
mass forcing. Dropping the delta z term is invalid even when both histories
have zero additive mass remainder. The matrices can amplify a decaying b_j:
for scalar A=2, b_j=2^(-j), d0=0,

 d_N=(2^(N+1)/3)*(1-4^(-N)).                                    (3)

Thus high-order per-step decay is not by itself a cross-scale error estimate.
The exact verifier checks (2) against directly iterated affine maps, and (3).

## Coupled reset stability with the actual signs

At a single scale use the W6 residual on the WHOLE compact rectangle
[-r_beta,r_beta] x [-r_mu,r_mu]. Import own gains m1,m2>0, cross Lipschitz
constants c12,c21>=0 and continuity. These constants concern residual response,
not the signed mass mu. Let D=m1*m2-c12*c21>0. If d,d0 are roots of actual and
reference residuals and |F(d0)-F0(d0)|<=eta componentwise, then

 |d-d0| <= 1/D [[m2,c12],[c21,m1]] eta.                          (4)

For each component, compare F(d) with F(d0), splitting via the rectangle
corner as in W6: m_i |delta d_i|<=eta_i+c_ij|delta d_j|. Multiply the two
inequalities by the entrywise nonnegative inverse displayed in (4).
This proves a posterior bound; it does not prove either root exists.
For existence require the actual WHOLE-domain face budgets

 |F_i(0)|+c_ij*r_j<=m_i*r_i.                                    (5)

Continuity and the strict D condition then give W6's unique continuous root.
If reference center bounds are f_i, replacing |F_i(0)| by f_i+eta_i is valid
only with a uniform residual comparison that includes the center. For a
parameter modulus omega_i(x,y) of the full residual, the same inverse in (4)
gives the root modulus. Constants must hold on the entire common compact domain.
At D=0, F(d)=(d1-d2,d2-d1) has a line of roots; loss of conditioning is real.
Positive D alone does not imply (5), a wavefunction interval or next-input
admission. All three are separately tested. No new free scalar replaces z.

## What higher-order decay can buy, conditionally

Suppose an independently proved UV lower bound beta_j>=B+a*j, B,a>0, applies
in the direction indexed here (this is UV indexing, NOT the coarse-step j
above), and a scalar UNAMPLIFIED invoice is

 b_j <= C_p*(4/beta_j)^p + C_np*exp(-c*beta_j/4),                 (6)

p>1, c>0, nonnegative fixed constants. The decreasing integral test and geometric
series give a horizon-independent upper bound on the total invoice:

 C_p*4^p*(B^(-p)+B^(1-p)/(a*(p-1)))
       + C_np*exp(-c*B/4)/(1-exp(-c*a/4)).                      (7)

For p=1 the comparison majorant sum with beta_j=B+a*j grows logarithmically;
the lower bound beta_j>=B+a*j alone does not imply divergence of the actual
invoice (faster growth may make it summable). For p>1 the majorant is summable.
Equation (7) is NOT the bound on (2) unless its product weights are controlled.
For arbitrary varying beta_j/calendar use the finite sum itself. Neither (6),
the positive UV slope lower bound, nor the missing full-source lower denominator
is proved for the generated Wilson–Majorana history. In particular an
exponentially small numerator divided by a smaller signed normalizer may grow.

## Stop at the first unpaid interface

A certificate for a finite prefix must list, at EACH actual scale:
1. common field/source/thermal domain and exact reference; q<1 and all required
   ordered marked jets, lifted moments, lift and volume conversion costs;
2. nonzero signed body with a quantitative source normalization bound, and the
   full connected interaction remainder; a determinant-only entry is invalid;
3. actual blocked reference-shell comparison, every thermal tensor (or proved
   common scalar), and the total beta invoice <= drift, drift/log L<=J^-2;
4. rectangle continuity, D>0, all four face signs via (5), physical mass
   orientation and the required positive z interval;
5. admission of the entire output and the next source family, plus comparison
   margins sufficient to stay in K_{j+1}.

Stop at the first unproved or failed item, not only a numerically false item.
A failed sufficient test does not prove the physical flow fails. A finite
passed prefix cannot certify future scales, infinite volume, or the continuum.
The high-winding counterexample proves that an absent higher-jet supplier cannot
be repaired by repeating lower-order samples. The source's two-step flat
misalignment obstruction also prohibits carrying the bare gap to every later
history without a new argument. This packet leaves these physical estimates open.

Validation is in `../06/verify_shaoyang_higher_jets.py`; the standard-library
rational fixtures are not the physical RG map. No Lean build or acceptance claim.
