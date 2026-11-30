# Independent review of exact vacuum-center mean integration

**Pass at the stated scope.** Reviewer: ChatGPT, GPT-6 Astra Pro,
`/root/current_margin_audit`; human operator: Li Botao. The reviewed
proof and primary program are authored by `/root`. I reviewed the
source geometry, exact change of integration order, covariance signs,
combination with center pairing, finite interval directions and physical
scope. Read-only replay against the frozen receipt exited zero.
Two presentation corrections were requested and made before these
bindings: the braces in equation (7), and identification of the second
term on the right of equation (14). No mathematical correction was
required. This review supplies no additional primary group.

## Frozen bindings

| Packet-relative file | SHA256 |
| --- | --- |
| `averaging/complete_vacuum_mean_integration.md` | `2741e34ea9e68296e76e9017ae3b362714c397e3767a45cea24a4c25a156fef6` |
| `averaging/verify_complete_vacuum_mean_integration.py` | `02cc1651aa39879a45a51ebda9b5b7d751b5b886cbff22285e9b2d5a9985f299` |
| `averaging/vacuum_mean_integration_receipt.json` | `57edef87d868f82c933192a2df8e2156dee697c6bc3c34e45055a38c0aedb92f` |
| `contractions/complete_electric_center_contraction_certificate.json` | `c37edc8cd9272e681c6f4372e0069f4f7b6978b030ce37bb82872549e5cb9a27` |

## Original source support and exact amplitudes

The declared source-invariant selected signs lie outside all four sink
cuts and both selected probe edges. The complete unshifted current
uses only two of the four sink cuts. The centered full supercurrent
and electric current use all four; magnetic clovers contain no selected
temporal link. Thus the same set is absent from all six original
readout polynomials. The full adjoint Wilson matrix, every complementary
Pfaffian, the partition-function Pfaffian and all mass insertions are
center invariant. This proves the claimed common support statement
without assigning coefficients to the original sources.

The selected stars contain no common selected sign. Their finite sums
therefore factor at fixed remaining links. Averaging the amplitudes
before applying Cauchy--Schwarz is exact Haar invariance and finite
Fubini. Writing the resulting integral over the full original Haar
domain is valid: the integrand is constant along the finite orbits,
and normalized Haar still has total mass one. The two means remain
functions of the continuous links. No division by their values or
replacement of the physical current occurs.

The caveat concerning force and Ward-contact insertions is necessary
and correctly present. Their complete source-weighted sign sums must
be taken unless the contact's support has independently been checked.
Mass insertions satisfy the original support statement directly.

## Covariance subtraction and both center operations

Equation (7) retains exactly the variances of both full vacuum weights
and their signed covariance, with coefficient \(-2\). Equation (8)
is the full squared centered difference whose conditional average
equals that scalar covariance expression. It is nonnegative for any
real values of the two remaining weight factors. Multiplication by
the complete source outer product therefore proves positive
semidefinite order, including the signed off-diagonal source entry.
The author program checks the same identity for all three original
source products and retains all three weight coefficients.

The two-slice spatial-center change affects only the four marked
temporal cuts. Hence it leaves each vacuum star, and both exact vacuum
means, unchanged. The two finite center operations commute. The
odd-paired expression in equation (9) follows exactly from the complete
source sign reversal. Applying the covariance identity to the two
complete odd weight differences is valid even when those differences
have either sign. The resulting error matrix is no larger than either
the unpaired mean-integrated matrix or the previously paired matrix
before the vacuum sums.

The very large conditional Schur coefficient belongs to the latter
unaveraged second moment. It cannot be transferred across the exact
covariance subtraction. After amplitude averaging the two vacuum
factors are constants on their already summed signs, and their
two-function Gram determinant is exactly

\[
\langle w_{\mathrm{vac}}\rangle_{\mathrm{vac}}^2
\langle w_{J,\mathrm{vac}}\rangle_{\mathrm{vac}}^2
-\left(
\langle w_{\mathrm{vac}}\rangle_{\mathrm{vac}}
\langle w_{J,\mathrm{vac}}\rangle_{\mathrm{vac}}
\right)^2=0.
\]

This is a change in the exact error bound obtained from the same
physical amplitudes. It does not contradict the independently reviewed
conditional obstruction for the earlier squared remainder.

## Conditional finite-cutoff arithmetic

The endpoint input is bound to the complete retained-character receipt
at \(N=36,J=228\), with all 229 labels and 4096-bit outward endpoints.
All endpoints are positive, so the sixth-power and sum operations are
monotone. Subtracting the upper ratio endpoint from one gives the lower
deficit, and subtracting the lower endpoint gives the upper deficit.
The denominator is exactly \(1+36^{-48}\). There are exactly 497662
source-invariant signs.

Bernoulli's inequality applied to the ratio and its reciprocal gives
the strict lower and upper endpoints in equation (12). The lower
rational function is increasing in the positive one-star deficit.
The code therefore substitutes the correct endpoints. The executed
fine enclosures in equation (11), the binary interval
\((2^{-811},2^{-810})\), and its squared interval
\((2^{-1622},2^{-1620})\) all follow.

I also independently recomputed the binary interval from the separately
reviewed positive and alternating omitted-tail receipt, without
importing either interval program or using the retained 4096-bit
endpoint data. That exact rational calculation gives the enclosing
scaled bounds

\[
\frac{1592157767}{10^9}
<2^{811}\left[1-
\left\{\frac{k_{228}(1)^6+k_{228}(-1)^6}{1+36^{-48}}\right\}^{497662}
\right]
<\frac{1592157771}{10^9}.
\]

They independently reproduce the strict binary interval and contain
the finer author enclosure. The calculation is recorded in
`vacuum_mean_omitted_tail_crosscheck.json`; it adds no primary group.

## Acceptance scope

The proof retains both original physical histories, both thermal arcs,
both finite-character electric boundary pieces, all source contacts
and the actual \((Z_Nc_2)^4\) divisor. The aligned-star deficit is
only a conditional vacuum-factor result. The marked weight difference,
its full signed mixed product, the original sources, the remaining
continuous gauge integral and the actual current comparison remain
unevaluated. No electric origin exclusion, physical numerator endpoint,
determinant margin or admissible small-ratio family follows here.
These limitations are explicit and match the receipt. The reviewed
score remains \(1011/25\), and completion credit is zero.
