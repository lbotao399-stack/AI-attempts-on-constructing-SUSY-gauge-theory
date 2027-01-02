# Exact finite Ward renormalization relation and the boundary of the initial small-box rates

Status: source-level algebraic constraints and exact rate refinement, no physical Z selection, no proof of continuum current normalization or target gate. Do not identify the existing wave factor with composite-operator Z.

## Higher coefficient growth is allowed in the actual flagged estimate

The proof of Continuum.Pastures.wear actually contains a stronger bound before the final Aqua conclusion. In its source notation F(i)=vast(x)(i)=x tame(x)^2, and U(i)/F(i)→0 is proved using the actual flagBill, path and horn estimates. Its pointwise derivation gives

    outsideRatio(i) = Eflag(i)/drip(i) <= exp(U(i)-w F(i)).

Because w>0 is the original fixed path penalty, eventually U/F<=w/2, so

    Eflag/drip <= exp(-(w/2) F).

The source ends with an Aqua bound in N by additionally using N<=F; the displayed stronger inequality retains the earlier algebraic estimate. At level zero beta=x, Mint.Site.burn and Continuum.Late.flag_value give F=exp(2*(log(log beta))²). Since F/log beta→infinity, this exponential beats every fixed power of beta as well as every polynomial in N (AdmittedSeries.exp_bound: N<=F). The original costR denominator adds inverse goodShare, polynomial in N at fixed b,l. Thus the actual normalized flagged contributions of fixed-degree joint marks remain superpolynomially small in this initial sequence for coefficient bounds M0<=C beta^p N^r with fixed real p,r. This uses the true Eflag/drip estimate, not the generic exponential-in-volume Tableau.TV bound. No statement is made for arbitrary faster growth than exp(o(F)).

The unflagged sector is different. Each actual bare strength factor carries tame(beta)=beta^(-1/2)*exp((log(log beta))²), including after Wick ordering (its gauge coefficient remains a scalar). For j such factors and M0 growing no faster than beta^p N^r before their tame factors, the resulting normalized absolute bound tends to zero faster than every polynomial in N if p<j/2. Indeed its logarithm is bounded above by

    (p-j/2) log beta + O((log(log beta))²)

with negative leading coefficient. The estimate does not force decay at p=j/2 or above. In particular a fermionic strength renormalization comparable to tame(beta)^(-1) is outside the prior bare suppression regime; a nonzero limit is not proved by that observation. Nor does a lower bound on coefficient size guarantee a physically nonzero correlation. The actual Target Z only constrains parity, hence no polynomial growth assumption about it can be silently imported. Sector-averaged vanishing along the initial small-box sequence is not by itself a theorem about individual Wightman sectors.

## Finite Ward relations with actual site contact and volume normalization

Use exactly Paper.Step24 and Paper.Target.latticeCorrelation. At each finite lattice let B=(B_+,B_-) be the two actual local centered bilinears. Let F be the column of independent antisymmetric strength-spin species (rho<sigma, s). The redundant rho=sigma entries are zero and the swapped entries are negatives, so first reduce to this quotient basis; no inverse of a matrix on redundant species is assumed. For each alpha define the exact two-row map K_alpha by Paper.Step24(4):

    (delta_(x,alpha) B_u(y)) = -beta * 1_(x=y) *
                                sum_(rho,sigma,s) (gamma_rho gamma_sigma half(u))_(alpha,s)
                                                       F_(rho sigma s)(y).
    In column form delta_x B(y) = -beta * 1_(x=y) K_alpha F(y).

The definition includes the full ordered rho,sigma sum with its factor from antisymmetry when reducing to independent species. half(u) is the actual chirality projector. The opposite chirality delta is not set to zero except by the explicit K_alpha entries. There is no additional variation of the constant -6. The same-site formula and the distinct-site zero are exact parts (3),(4) of Step24; for products use its exact graded derivation law.

For finite nonzero scalar q (not fixed by the source), define the normalized local variation q delta_x, and smear it on the lattice with sum_x h(x) q delta_x. There is deliberately **no a^4** here: the given site Kronecker contact sum_x h(x)1_(x=y)=h(y) exactly. This corresponds to a global charge acting at a local field with a smooth spatial cutoff h, not smearing a density with a different normalization. If a^4 were inserted here, the contact coefficient would also be rescaled by that same a^4.

Suppose first actual renormalized basis fields at this lattice are B^R=Z_B B and F^R=Z_F F, where Z_B,Z_F nonzero scalar constants. This is only a special chiral-diagonal choice consistent with Target parity, not asserted as the user's selected physical Z. The exact smeared transformation coefficient multiplying K_alpha F^R is

    w_E = -q beta Z_B/Z_F.

The subscript E stresses this is the Euclidean finite coefficient; a Minkowski charge may include continuation factors. Both sides include the same test h(y) from the site Kronecker contact.

Now smear the finite Ward equation (Step24(1)) over x with the same h and q. For each direction mu the exact periodic finite-sum identity is

    sum_x h(x) [S_mu(x)-S_mu(x-e_mu)]
       = -sum_x [h(x+e_mu)-h(x)] S_mu(x)
       = -a^(-3) [a^4 sum_x D_mu^+ h(x) S_mu(x)],

where D_mu^+ h(x)=[h(x+e_mu)-h(x)]/a and a is the actual physical site spacing. The last expression is in the same a^4 Riemann normalization as the target field smearing. This identity is exact by translating the summation index on the periodic lattice. A compactly supported physical h away from the centered chart seam is eventually the same ordinary finite difference when Na→infinity; no continuum differential approximation is used in this finite identity.

The bare current structure is S_(mu,alpha)(x)=J_(mu,alpha)F(x), with J the exact gamma product sum of Paper.Step24.current. The coefficient multiplying its renormalized field-current in the smeared divergence term is thus

    z_E = q beta/(4 a^3 Z_F),

with the overall minus sign of integration by parts displayed above. The smeared breaking term is separately q sum_x h(x) <O breaking(x)>, not multiplied by the derivative normalization and not assumed absent. Const O/normalization denominators are the same original latticeIntegral in every term. For these scalar choices

    w_E/z_E = -4 a^3 Z_B.

This is a finite algebraic consistency relation, not a proof of a nonzero continuum charge. If finite nonzero Euclidean current and transformation coefficients were to converge in this scalar, no-extra-counterterm situation, a^3 Z_B would need a finite nonzero limit. If z_E has mixing or breaking contributes a surviving current counterterm, the scalar conclusion must be updated. The two physical coefficients z,y in Target.QuantumTheory.supercurrent and w_ne are separate continuum data; y is not proved zero by this calculation.

## General matrix renormalization (scope)

The target only excludes parity mixing. On a chosen independent fermionic basis where the actual strength matrix Z_F has an inverse, and any two-by-two bilinear matrix Z_B, the exact finite contact is

    delta^R B^R(y) = -q beta Z_B K_alpha Z_F^(-1) h(y) F^R(y).

The coefficient row of the true bare divergence after the same summation by parts is

    q beta/(4 a^3) * J_(mu,alpha) Z_F^(-1),

with the same overall minus and separate breaking. If Z_F is singular, keep the original product Z_B K_alpha acting on bare F and do not invert it; a compatible row factorization through the specified Z_F would itself be required. Even for invertible matrices, target transformation requires specific Weyl/chirality and Lorentz-conjugate rows after continuation, and the current row must be identified with the two allowed structures z J+y J' plus any actual improvement/breaking contribution. These identities constrain actual renormalization data once supplied; the finite Ward identity does not choose those data or ensure the necessary nonzero contact.

## Actual native wave factor is not the composite renormalization

Paper.Step10.Ladder.rescaling and Step13.History.step bound each actual onsite wave parameter w_j by P.R0(P.expected j). Preparation.app.fiscal supplies Fief.Bank.sizeK(P.R.L,2,P.R0). By sizeK.low to degree 1 and sizeK.spine, R0(x) tends to zero; Setting.expected_large gives R0(expected j)→0. The native scaleZ factor uses exp(-plankP(w_j)), whose absolute weighted row/column norm and inverse are <=exp(sqrt(3)||w_j||/2) by the actual onsite spin/color block computation used earlier. Thus the product of just these physical onsite wave factors along any finite history of depth k, with the original fixed setting and expected sequence, is bounded above together with its inverse by

    exp((sqrt(3)/2) sum_(j<k) R0(expected j)) = exp(o(k))

by Cesaro. This is a bound for the wave rescalings alone, not the full insertion transport through the block embeddings, nor the actual composite-field Z. No operator on discarded states has been declared identity, and no anomalous dimension has been computed. The finite Ward normalization relation above concerns composite local operators, so setting their Z equal to the one-body wave factors would be an unjustified replacement.

The genuine all-scales history also demonstrates why our initial Pastures rates cannot be imposed on the final fine lattice with fixed prescribed x. Paper.Step10.expected_step and Step13.History.near give beta_j between one-half and twice the expected affine sequence expected j=x+j*billX. The actual finite sides grow as N_j=N_0 L^j at fixed ratio L>=3. Thus at large j for fixed x, beta_j=O(j) but log N_j>=j log L. The condition N<=exp(2(loglog beta)^2) of AdmittedSeries is violated by such growing fine sides, and beta/log N stays at most a fixed constant. Our local-rate conclusion with beta/log N→infinity applies only to the genuine small-box initial Pastures input satisfying that condition, not arbitrary deeper fine histories where the physical continuum scaling is sought. Even if the threshold still shrinks, exp(-c beta_j) only guarantees a specific polynomial in N_j; it must beat the actual marked polynomial and denominator costs, with exact constants. No such whole-depth proof follows from the initial result. This separates the true finite Ward identities, native wave estimates and required actual continuum composite renormalization from the remaining all-scale marked reconstruction and anomaly problem.
