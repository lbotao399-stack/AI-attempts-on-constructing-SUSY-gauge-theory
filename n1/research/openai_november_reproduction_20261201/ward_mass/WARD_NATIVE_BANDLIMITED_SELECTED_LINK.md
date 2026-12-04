# Exact irrep-local Ward factors on the perfect plaquette cover

On the original even rectangular perfect plaquette cover, condition on the exterior links using the positive pure Wilson measure, and integrate the oriented Pfaffian/marked cofactor Grassmann polynomial without dividing by the configuration Pfaffian. One selected link \(q\in S^3\) has conditional weight \(e^{\lambda\cdot q}/F(\lambda)\), \(F(\lambda)=2I_1(\|\lambda\|)/\|\lambda\|\). Keep the native AP seam and original coherent mark polynomials.

The selected Majorana link term is \(\xi^T[(CP_\mu)\otimes R(q)]\zeta\), where \(R=\operatorname{Ad}(q)\), \(P_\mu\) is the rank-two Wilson spin projector (on the directed hopping orientation), and any native temporal seam sign can be put into the fixed spin factor. The skew transpose in the precision is included in this single exponent and is not a second independent term. By fixed complex left/right changes of bases reduce the rank-two spin map to \(I_2\) on its active subspaces. At Grassmann order \(k\) the coefficient of \((\xi^T B\zeta)^k/k!\) is the ordered \(k\)-minor of \(B\), times the q-independent Grassmann permutation sign. For \(B=I_2\otimes R\) minors either vanish by unmatched spin occupancy or split into ordinary minors of each \(R\). An ordered \(2\times2\) minor of \(R\) is its complementary entry with the cofactor sign, because \(R\) is orthogonal and \(\det R=1\); an order-three minor is one. This proves exact bandlimit at integer spin 2:
\[
 \Lambda^k(V_1\oplus V_1)=\bigoplus_{a+b=k} \Lambda^aV_1\otimes\Lambda^bV_1,\qquad
 \Lambda^0V_1=\Lambda^3V_1=\mathbf1,\quad \Lambda^1V_1\simeq\Lambda^2V_1\simeq V_1.
\]
Hence the exact link Grassmann exponential has coefficient functions in a 35-dimensional Peter–Weyl span \(1^2+3^2+5^2\), equivalent to quaternion degree at most 4 on \(S^3\), improving the naive degree 12. This holds independent of any exterior Grassmann coupling. Two replicas sharing the **same** selected q for covariance have spin at most 4 (165 coefficients, degree at most 8). A specific explicit source factor expands in the spin of its genuine link representation, and its product with these unmarked factors uses the corresponding tensor-product ceiling. Fixed marks do not justify discarding their channels; each field source, temporal seam and contact remains in its original polynomial.

For ordinary conditional moments let \(\lambda=ru\), \(u\) a unit quaternion for \(r>0\), so that \(q=uh\) has central Boltzmann factor \(e^{r\operatorname{Re}h}\). Schur's lemma and the \(S^3\) angular density \((2/\pi)\sin^2\theta\,d\theta\) give
\[
 \mathbf E_{\lambda}D^j(q)=D^j(u)\,I_{2j+1}(r)/I_1(r).
\]
Indeed the central character integral, with \(\chi_d(\theta)=\sin(d\theta)/\sin\theta\) and \(d=2j+1\), is \(I_{d-1}(r)-I_{d+1}(r)=2d I_d(r)/r\). It is convenient to avoid division by \(r\) entirely (including vanishing staples): with \(M(\lambda)\) the linear fundamental quaternion matrix, define \(\Phi_d(r)=\sum_{n\ge0}(r^2/4)^n d!/[n!(n+d)!]\); then
\[
 \mathbf E_{\lambda}D^j(q)
 = \frac{\Phi_d(r)}{2^{2j}d!\Phi_1(r)}\ \operatorname{Sym}^{2j} M(\lambda).
\]
The norm is only needed as \(r^2\), and \(\Phi_1\ge1\). After \(n\ge\max(1,\lceil r\rceil)\), the successive absolute term ratio is at most \(1/4\); one obtains simple directed geometric tails. This also handles half-integer spins of explicit marked factors.

In the unmarked one-replica case the only required tables for \(R\) and \(R\otimes R\), away from \(r=0\), are
\[
 \mathbf E R(q)=c_1R(u),\qquad
 \mathbf E[R(q)\otimes R(q)]
 =(R(u)\otimes R(u))(P_{\rm sc}+c_1P_{\rm anti}+c_2P_{\rm st}),
 \qquad c_j=I_{2j+1}/I_1,
\]
where the projections on \(3\times3\) tensors are scalar, antisymmetric and symmetric-traceless. For example \(\operatorname{cof}_{33}R=R_{11}R_{22}-R_{12}R_{21}=R_{33}\). Its exact integrated value is \(c_1R_{33}(u)\), not \(c_1^2 R_{33}(u)\) as replacing the hop by its mean would give. Thus the induced quartic/multihop terms must remain; the conditional integration does not produce a single effective free Dirac operator.

For the hard mask on the unique selected link of one spatial plaquette, apply the link's full untruncated normalizer but replace the numerator table by the truncated angular integral. The bandlimit still reduces the number of matrix-element integrals (though rotational symmetry around the staple need no longer diagonalize them). Exact enumeration, then contraction with the exterior and all endpoint Grassmann variables, gives the full signed row and vacuum conditional polynomials. AP positions, original external hoppings between lines, and the original independent-history determinant are not altered. This is an exact compact table for a native local chart, not an evaluation of the remaining exterior integral or a score claim.

An exact modular replay checked 59,136 minors of the two-spin oriented link coefficient against the reduced Hodge formula and 15,552 tensor projector intertwining identities on 64 Cayley quaternions.

## Exact sign of the induced two-hop contact

In the rotated frame subtract the two-hop coefficient obtained by replacing both copies of the rotation by their conditional mean. Its three eigenchannels are exactly
\[
 (1-c_1^2)P_{\rm sc}+(c_1-c_1^2)P_{\rm anti}+(c_2-c_1^2)P_{\rm st}.
\]
For every \(r>0\) the first two are strictly positive and the third strictly negative. The inequality \(0<c_1<1\) follows from \(I_1-I_3=(4/r)I_2>0\). To see \(c_2<c_1^2\) directly, the coefficient of \((r/2)^{6+2k}\) in \(I_3^2-I_1I_5\) is, by Vandermonde's binomial identity,
\[
 \frac{\binom{2k+6}{k+3}-\binom{2k+6}{k+1}}{k!(k+6)!}>0 .
\]
The normalization \(2I_1(r)/r\) of the central Haar density implies \(I_d(r)/I_1(r)\to1\) by convergence of the central measure to identity and continuity of the fixed characters. The recurrences \(1-c_1=4I_2/(rI_1)\), \(c_1-c_2=8I_4/(rI_1)\) then show that, multiplied by \(r\), the three channel coefficients converge to \(8,4,-4\). This contact is a tensor hopping kernel, not a covariance quadratic form. It has a signed contribution even deep inside an ordered large-staple chart and does not determine an exterior Ward sign.

At the frozen, aligned six-staple exterior with the prescribed β=4 log 36, r=6β is approximately 86.00445452. A 55-place directed Bessel replay gives the three contacts approximately +0.08931234854, +0.04361190919, −0.04159621206. It retains both hop orientations and exact irrep projections; no unrestricted average is involved.

[Exact local replay](check_ward_native_bandlimited_selected_link.mjs).
