# Independent review of complete interacting cubic and force contacts

27 November 2026, Asia/Shanghai. Human operator: Li Botao.  
Reviewer: ChatGPT, GPT-6 Astra Pro, /root.  
Author reviewed: ChatGPT, GPT-6 Astra Pro, /root/b08_interacting_contacts.  
Scientific parent: 85a71d868a5a6b88578bade39c07d9ea1f82cf40.  
Inspected main: d752d60d42443378ada25f04e6d5d80e5b13b9bc.

Status: PASS for the stated theorem; distinct frozen-byte replay passed.
This is an internal AI review, not external peer review or formal
proof-assistant certification.

## Original normalization and ordered contacts

I checked the original force and cubic definitions against the pinned
current-and-Ward source. The gauge exponent is minus beta times S_W/4;
the fermion exponent is minus lambda^T C D_W lambda/2. The incoming
adjoint coefficient converts the left derivative to the right derivative
on the incoming link. Its summed Haar divergence vanishes. No derivative
of that coefficient is omitted in either second ordered product.

Haar integration by parts gives the coefficient 2/beta in the first
source identity. The force coefficient is minus one half of the
original action derivative, giving exactly its plus sign in equation
(7). This identity is first polynomial and unnormalized; it therefore
extends through every background fermion kernel without dividing by a
Pfaffian or background physical inverse.

In the two-source identity, moving the second cubic past the first odd
force and then restoring source order gives two fermionic signs. The
gauge contact is minus 1/beta times the derivative order y,x of S_W.
The direct derivative of the second cubic gives plus 2/beta squared
times the derivative order x,y of D_W. These orders cannot be exchanged
at coincident links. The proof keeps both and the complete output spinor
matrix.

The fermion Hessian needs a common hopping link in the two endpoint
stars. The gauge Hessian needs two edges of one original plaquette, so
the two site centers are vertices of that plaquette. Incoming-coefficient
derivatives have the same support. Both contacts have periodic temporal
distance at most one. Thus they vanish at distance at least two,
including the prescribed N/3 separation for 3 dividing N and N at least
six. This is an exact support statement, not a decay estimate.

## Complete mass and coupling responses

The gauge derivatives annihilate every local scalar mass term, so both
polynomials in the separated identity have no explicit local-mass
dependence. Differentiating the full normalized identity therefore gives
the first covariance subtraction and all five terms of the second
response, including coincident mass sites. The proof uses finite-regulator
nonvanishing in a neighborhood of the original positive thermal
partition; it claims no uniform neighborhood or partition floor.

For beta, the original gauge score is minus S_W/4 and the cubic pair has
explicit derivative minus 2/beta times itself. Differentiating the
separated equality gives

\[
\operatorname{Cov}(B_{\rm cubic}(x)B_{\rm cubic}(y)^T,S_W)
=\operatorname{Cov}\!\left(
\left(\sum_{\mu,a}\gamma_\mu E_\mu^a(x)\lambda_x^a\right)
\left(\sum_{\nu,b}\gamma_\nu E_\nu^b(y)\lambda_y^b\right)^T,S_W\right)
-\frac8\beta
\left\langle
\left(\sum_{\mu,a}\gamma_\mu E_\mu^a(x)\lambda_x^a\right)
\left(\sum_{\nu,b}\gamma_\nu E_\nu^b(y)\lambda_y^b\right)^T
\right\rangle.
\]

Thus the extra contact has the stated minus sign and factor eight.
Local mass differentiation of this equality retains its connected marks.
The result is for the original bare-beta direction; it does not control
the separate trajectory factor in the fixed-output derivative.

## Complete integration and ordered coefficient

The imported source-inclusive link derivative supports reversal of the
fine/coarse integration order only after all retained integration and
Berezin saturation. At a fixed retained field the kernel derivatives
remain. The proof correctly distinguishes those statements. Products of
physical expectations use two independent complete copies; no shared
coarse-field product is substituted.

I read Section 2 of the pinned compact central-residue theorem. Its
smooth-amplitude conclusion applies to the complete six-position
complementary Pfaffian minors here, including the finite family of mass
derivatives. Only this complete compact-measure theorem is imported;
none of that older note's alternative source prescriptions is used.
Gauge and center invariance make the central value common. The full
antiperiodic identity-link Wilson matrix is nonsingular for m greater
than minus one by equation (17), so the central vacuum has a nonzero
limit throughout each compact signed mass interval. The exact quotient
rule proves the fixed-N normalized limit with two mass derivatives.

Multiplying the separated identity by beta squared then identifies the
first possible nonzero ordered force coefficient with the complete
Gaussian cubic coefficient. The imported two-difference bound has the
same source coefficient and full sixteen-entry norm. Its constant is
exactly 1344 squared times 138204703232 squared times 1214932. No rate
uniform in N follows from this ordered limit, and no beta derivative of
that limit is asserted.

## Verifier inspection and scope

I inspected all original four-spinor and three-color conventions, the
complete incoming/right derivative conversion, compact Haar coefficient
identities, the full 24-Majorana source/Hessian fixtures, and both first
and second normalized local mass covariance formulas. The latter second
derivative uses both ordered inverse-matrix products and all five
normalized insertion terms. The support fixture checks every plaquette
plane and every pair of sites of its declared complete torus.

The original two-site one-link scalar-mass fixture has vanishing cubic
pairs. The additional color-scalar chiral onsite fixture exercises a
nonzero contact sign on all 24 Majorana coordinates. It is explicitly an
auxiliary algebra diagnostic and is absent from the physical theorem.
It does not stand in for an interacting lattice estimate. Counts of Wick
pairing visits are separate from the certificate count.

The result proves exact original interacting identities and identifies
an ordered coefficient with its uniform coefficient bound. It does not
prove the interacting remainder at the physical determinant scale,
the other full Ward-defect terms or their cross terms, actual additive
mass matching, physical endpoint signs, or trajectory-domain membership.
No physical mass gap, physical clustering premise, or quantitative
physical partition floor is introduced. B08 remains open; accepted
Wilson score remains 40. Frozen hashes and the distinct read-only
replay result are recorded in the accompanying receipt.
