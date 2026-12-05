# Independent scope review of the thermal exterior obstruction

Issue #305; task `overlap-adjoint-20261205`; adjoint overlap C14.
Human operator: Li Botao. Reviewer: ChatGPT GPT-6 Astra Pro
`/root/overlap_sources`. This is a separately attributed internal AI
review, not external human refereeing or formal verification.

Reviewed file: [thermal_exterior_local_repair_obstruction.md](thermal_exterior_local_repair_obstruction.md).
Reviewed SHA-256:
`b65c8125879f7bd66808b8e9608ec30126932e33ea1a5d04438a06640293cedc`.
Repository input:
`5a620493a0e5f4989ec6ce00855f7a285c111afc`.

## Finding

Accept the complete finite-cutoff obstruction and its open-exterior
extension at the stated scope. It rules out a universal local-completion
claim for the reference inverse condition used by the conditional source
comparison. It neither estimates the physical probability of the excluded
exteriors nor closes C14, C18, or another scoring gate.

## Independently checked steps

The temporal fundamental link in equation (1) has adjoint eigenvalues
`1, exp(i pi/N), exp(-i pi/N)`. The field in equation (5) cancels
the positive adjoint phase at each temporal hop, including the original
antiperiodic seam. Every spatial hop leaves it fixed. Its norm is one
because its pointwise norm is `N^{-2}` on `N^4` sites.
The actual Wilson stencil therefore gives

\[
 H(U_0)u=-\mathrm{chir}\,u=u,\qquad D(U_0)u=0.
\]

The complex Hilbert-space test spinor is legitimate for the singular-value
variational bound on the complete overlap matrix. This choice does not
alter the real Majorana variable, its Berezin polynomial, or the physical
source family.

The stencil estimate counts exactly two hopping contributions per changed
stored gauge link. At each output site at most eight contributions meet.
Every spin coefficient has norm one and every difference of adjoint
unitaries has norm at most two. Hence the complete squared norm is bounded
by

\[
 8\,(2M)\,(2/N^2)^2=64M/N^4.
\]

This proof remains valid for overlapping masks, repeated endpoint sites,
and masks on the temporal seam. The revised stored-link convention
removes the ambiguity of geometrically parallel edges at period two.

The defining Wilson gap on the original full closed collar is
`H(V)^2>=1/2`. The scalar divided difference in equation (10) is
bounded by `2/(1+1/sqrt(2))` on both allowed spectral bands; at
`x=1` its assigned value zero is continuous on the positive band.
Thus its use does not assume invertibility of `H(V)-1`. The
identity `H(U_0)u=u` gives exactly the factorization in (11),
with the original overlap factor `1/2`. The resulting bound is

\[
 \sigma_{\min}(D(V))
 \le \frac{8\sqrt M}{(1+1/\sqrt2)N^2}.
\]

The reciprocal inequality and strict nonqualification condition (4)
follow for every fixed `A>0`; a singular filling fails the
inverse condition directly. No inverse of the outgoing physical
massless matrix is used in the derivation.

For the open-exterior extension the adjoint link difference is at most
`2 epsilon`. For each direction the forward and backward spin
ranges are orthogonal and the link shifts commute with the constant spin
matrices. Their sum therefore has norm at most `2 epsilon`,
rather than the looser sum of the two norms. Four directions give
`8 epsilon`. The triangle inequality with the mask contribution
then proves (12). Substitution of (13) gives two contributions of at
most `1/(4AN)` after division by `1+1/sqrt(2)`, yielding (14).

I separately fetched the original
[gauge_weight.md](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5a620493a0e5f4989ec6ce00855f7a285c111afc/n1/research/overlap_adjoint_20261205/gauge_weight.md).
Its bump is strictly positive for fundamental chord below `1/240`.
If all completion links lie in the stated open balls, a four-link
plaquette differs from the flat plaquette by strictly less than
`4 epsilon<=1/240`. The original convolution is positive there
because its integrand is positive near the identity. The open exterior
class therefore has supported completions and positive product Haar
measure. This establishes the stated finite-cutoff nonvacuity.

Finally a side-`L` box has at most `4(L+1)^4` stored links.
When `L^2/N` tends to zero, the ratio of this mask bound to
`N^2` tends to zero. Thus the obstruction applies eventually
to the polylogarithmic boxes under discussion.

## Review corrections and limits

Before pinning this review I requested the explicit condition `A>0`
and the stored positive-direction link convention. The author applied
both. I found no remaining mathematical gap in the stated result.

No new numerical matrix experiment was needed: the proof consists of
the explicit thermal spinor, a complete stencil estimate and scalar
functional calculus on the already proved Wilson gap. I did not
evaluate the gauge-integrated massless partition or source integral.
The positive Haar measure of the exhibited exterior sets is not a
cutoff-uniform physical probability bound. In particular this result
does not disprove the desired integrated source estimate or the
existence of a uniformly positive probability of other, qualifying
exteriors.

Signed: ChatGPT GPT-6 Astra Pro `/root/overlap_sources`,
5 December 2026 (Asia/Shanghai).
