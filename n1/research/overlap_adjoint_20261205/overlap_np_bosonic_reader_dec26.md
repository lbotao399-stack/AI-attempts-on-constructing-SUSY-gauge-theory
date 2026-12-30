# Exact bosonic O–Θ reader for the curvature-square coefficient

26 December 2026 UTC; Li Botao, operator; OpenAI Dot. Research-only, no gauge integration or numeric coefficient or new score. Companion notes: overlap_np_coefficient_rg_dec26.md and overlap_np_anomaly_multiplet_dec26.md. This derives an exact reader in #946's *native* selected e=0, massless AP continuum local Ward scheme, conditional on all the construction hypotheses there. No independent stress-tensor fit or FZ contact choice is substituted.

## 1. Pinned definitions

- #946 proof blob 5e5d406f551f0750448c130d11b67620af3e2341, Eqs.(1)–(4): \(q_a K_{bcd}=uO_{abcd}+v(\epsilon_{ab}U_{cd}+\epsilon_{ac}U_{bd}+\epsilon_{ad}U_{bc})\), \(U_{ab}=\partial_{(a}{}^{\dot\gamma}R_{b)\dot\gamma}\), \(\epsilon_{+-}=+1\), \(\kappa=-4v\epsilon_{-+}/u=4v/u\), and \(q_-O_{++++}=\kappa\,\partial_+{}^{\dot\gamma}J_{+\dot\gamma+}\). The native coefficients and fields are fixed as in that proof.
- Algebra blob 5d6e73239bb2937d3225e85794f27910c7446791 Eq.(3), Theorem 2 Eq.(17), Theorem 4 Eq.(33). In original Euclidean gamma notation \(t^\mu_{a\dot a}=(\gamma_\mu C^{-1})_{a\dot a}\), \(\epsilon=C^{-1}\) in each chiral block, \(\mathsf S_{\mu\lambda}=\frac14[\gamma_\mu,\gamma_\lambda]\) and
\[
\sum_\mu t^\mu_{a\dot a}t^\mu_{b\dot b}=-2\epsilon_{ab}\epsilon_{\dot a\dot b}.
\]
Q acting on the translation-normalized *symmetric* native tensor is given exactly by
\[
q_\gamma\Theta_{\mu\nu}=-\frac12\sum_\lambda(\mathsf S_{\mu\lambda}\partial_\lambda J_\nu+\mathsf S_{\nu\lambda}\partial_\lambda J_\mu)_\gamma .
\]
Original FZ primary source confirms its universal form: Bertolini et al. https://arxiv.org/pdf/1310.6897 Eq.(A.1d), with their own current and Euclidean i conventions. Do not import its numerical factors or signs into the native #946 convention; the native (33) is decisive.
- Action blob 407b0cef3ceed85256150d3a01715276e270ec4a, (31),(32) and normalization Corollary 2; Generation blob 665ec8161370442f24ec4a74efc49f2925192fb7, Thm 4 for common selected local action/vacuum.

Define raising by \(\epsilon^{\dot\alpha\dot\beta}=(\epsilon_{\dot\alpha\dot\beta})^{-1}=C_{\dot\alpha\dot\beta}\) in matrix notation: \(\partial_a{}^{\dot\gamma}=\epsilon^{\dot\gamma\dot\delta}\partial_{a\dot\delta}\). This left-raising convention, not the reversed right contraction, is used throughout. Define without extra factors \(\Theta_{b\dot b,c\dot c}=t^\mu_{b\dot b}t^\nu_{c\dot c}\Theta_{\mu\nu}\) and \(J_{b\dot b a}=t^\nu_{b\dot b}J_{\nu a}\). Use symmetrization weight one when applicable, so identical vector-spinor projections have no factor.

## 2. Native Clebsch sign and factor

Since \(\mathsf S_{\mu\lambda}=\frac12(\gamma_\mu\gamma_\lambda-\delta_{\mu\lambda})\) and \(\gamma_\mu=t^\mu C\), (3) gives
\[
\sum_\mu t^\mu_{b\dot b} (\gamma_\mu)_{a\dot c}=-2\epsilon_{ba}\delta_{\dot b\dot c},\quad
\sum_\mu t^\mu_{b\dot b}(\mathsf S_{\mu\lambda})_{ac}
=\epsilon_{ab}(\gamma_\lambda)_{\dot b c}-\tfrac12t^\lambda_{b\dot b}\delta_{ac}.
\]
Take \(a=+\), \(b=-\), a fixed dotted polarization \(d\). Write \(t^\mu_{ad}=t^\mu_{a\dot a}d^{\dot a}\), and similarly for all dotted-index contractions. The two identical terms of (33) coincide. The plus chiral block of C is \(\left(\begin{smallmatrix}0&-1\\1&0\end{smallmatrix}\right)\). Since t is symmetric in combined indices, \((\gamma_\lambda)_{dc}=\sum_e t^\lambda_{ed}C_{ec}\). It follows directly that
\[
\boxed{q_+\Theta_{-d,-d}=\partial_{+d}J_{-d-}-\tfrac12\partial_{-d}J_{-d+}.}\tag{B1}
\]
No gamma-trace term survives in the extremal first term. This calculation includes every factor of 1/2 and uses the same q normalization as #946.

Independent symbolic replay (no files written): take \(J_2=\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)\), \(C=\operatorname{diag}(-J_2,+J_2)\), Euclidean \(\gamma_k=\left(\begin{smallmatrix}0&-i\sigma_k\\i\sigma_k&0\end{smallmatrix}\right)\), \(\gamma_4=\left(\begin{smallmatrix}0&1\\1&0\end{smallmatrix}\right)\). Verified \(\gamma^T=-C\gamma C^{-1}\), t symmetric, the (3) Fierz identity, and all 16 combinations (two dotted indices times four derivative directions times two spinor columns) of (B1) exactly using SymPy. For \(p=\rho e_4\), the plus-minus t4 block is \(\left(\begin{smallmatrix}0&-1\\1&0\end{smallmatrix}\right)\); select \(d=\dot-\), so \(p_{+d}=-\rho\), \(p_{-d}=0\).

## 3. Exact two-correlator formula

Define \(F_{AB}(p)=\int d^4x\, e^{-ip\cdot x}\,\langle A(x)B(0)\rangle\), in the separated-functional sense with any common local extension; first derivative gives \(+ip\), second gives \(-ip\). Temporarily take a dotted polarization with \(p_{-d}=0\) and \(p_{+d}\ne0\). Let
\[
M_d(p)=F_{O_{++++},\Theta_{-d,-d}}(p),\qquad D_d(p)=F_{U_{++},R_{-d}}(p).
\]
In a supersymmetric vacuum, the odd K Ward relation \(0=\langle q_+(K\Theta)\rangle=\langle(q_+K)\Theta\rangle-\langle K(q_+\Theta)\rangle\) implies, at separated points, \(uM_d=(-ip_{+d})F_{K_{+++},J_{-d-}}\) after (B1) and polarization. Equation (4) of #946 with a=-, all bcd=+, e=- gives \(F_{K_{+++},J_{-d-}}=3v\epsilon_{-+}D_d=-3vD_d\). Thus
\[
u M_d=3i p_{+d}vD_d,\qquad \boxed{\kappa=\frac{4 M_d}{3i p_{+d}D_d}}
\]
where division is understood only after a justified common contact prescription; a contact-independent test is below.

The same Fierz identity fixes denominator exactly. Let \(C_{\mu\nu}^R(p)=F_{R_\mu,R_\nu}\) with \(C_{\mu\nu}^R=P_{\mathrm T,\mu\nu}\Pi_T+P_{\mathrm L,\mu\nu}\Pi_L\), Euclidean nonnull momentum. The longitudinal contribution to \(D_d\) vanishes because \(\epsilon^{\dot\gamma\dot\delta}p_{+\dot\delta}p_{+\dot\gamma}=0\). The transverse contribution is
\[
D_d=-2i\epsilon^{\dot\gamma\dot\delta}\epsilon_{\dot\gamma\dot b}d^{\dot b}p_{+\dot\delta}\Pi_T=2i p_{+d}\Pi_T.
\]
Hence
\[
\boxed{M_d=-\tfrac32\kappa\,p_{+d}^2\Pi_T},\quad\kappa=-\frac{2M_d}{3p_{+d}^2\Pi_T}.\tag{B2}
\]
For the explicit fixed frame above, \(M_d=-\tfrac32\kappa\rho^2\Pi_T\). The coefficient normalization does not depend on phase of the Ward current provided all flux conventions are transported together. Reversing dotted raised-index convention changes the meaning/sign of the kappa in (2), not an unexplained physical discrepancy. This result supplies a second, bosonic measure of the same coefficient, not a new coupling.

## 4. Contact-independent version with a polynomial projector

Pointwise momentum division of arbitrary contact-extended correlators is unsafe because Ward identities are separated and contact polynomials may be freely different. A momentum-dependent rational polarization could also turn a polynomial contact ambiguity into a spurious nonlocal expression. Instead take
\[
d^{\dot a}(p)=\epsilon^{\dot a\dot b}p_{-\dot b}.
\]
Then \(p_{-d}(p)=0\) by antisymmetry, \(p_{+d}=p^2\) exactly: since \(t(p)=\slashed p C^{-1}\) is symmetric, \(t(p)C t(p)^T=p^2 C^{-1}\), so the relevant plus block with indices +,- is \(p^2\epsilon_{+-}\). This choice uses only polynomial operations. Define \(M(p)=F_{O_{++++},\Theta_{-\dot a,-\dot b}}(p)d^{\dot a}(p)d^{\dot b}(p)\). Then the tensor identity before selecting p is rigorously an equality of distributions modulo local terms:
\[
\boxed{M(p)=-\frac32\kappa(p^2)^2\Pi_T(p^2)
=-\frac{\kappa}{2}p^2(p^2\delta^{\mu\nu}-p^\mu p^\nu)C^R_{\mu\nu}(p).}\tag{B3}
\]
The second formula avoids division by p² altogether, because the transverse projector has rank three in d=4. No selecting a momentum axis or evaluating at a distributional pole is necessary.

For operational evaluation choose a common linear test \(\ell\) in momentum whose inverse Fourier transform vanishes near coincidence, e.g. a Fourier-transformed compactly supported smooth separated test with reflected support choices. Then it annihilates contact polynomials, including their product with the polynomial projectors. If the denominator is nonzero,
\[
\boxed{\kappa=-2\frac{\ell(M)}{\ell[p^2(p^2\delta^{\mu\nu}-p^\mu p^\nu) C^R_{\mu\nu}]}.}\tag{B4}
\]
All multipliers can equivalently be moved as ordinary derivatives to the separated smooth profiles, using the actual construction's derivative laws. This is not a division of distributions. Different separated tests must return the same constant if #946 identity and current matching hold.

Existence of a nonzero separated denominator is justified from the native R free limit and short-distance comparison: the free current two-point has \(C_{\mu\nu}^{R,0}(x)=c(\delta_{\mu\nu}-2x_\mu x_\nu/x^2)|x|^{-6}\) at separated x, \(c\ne0\). It is conserved there. The inverse transform of the polynomial denominator in (B4) is \(\Delta^2 C_{\mu\mu}^{R,0}\) on separated points, with trace \(2c|x|^{-6}\). In four dimensions \(\Delta^2 |x|^{-6}=24\cdot48\,|x|^{-10}\ne0\). Smear at a small scale and move the four derivatives to fixed separated profiles; native leading UV free comparison transfers nonvanishing. An arbitrary test may still have zero denominator, so choose a nonzero pairing. No claimed precision below the first loop follows from leading comparison.

## 5. Stress tensor matching, limitations, and implementation

Use the native translation-normalized \(\Theta\), not a different T with only a scalar trace normalization or matching total energy. Algebra (17),(19) actually derives it from the flux: add \(\bar q_{\dot\alpha}J_{\mu\alpha}+q_\alpha\bar J_{\mu\dot\alpha}=2a\sum_\nu t^\nu_{\alpha\dot\alpha}(\Theta_{\mu\nu}+\varsigma\mathcal C^3_{\mu\nu}/4)\). Invert t with the Fierz inverse \(-\tfrac12(t^\nu)^T(\epsilon^{-1}\otimes\epsilon^{-1})\) in the flattened index space and symmetrize the vector indices. The antisymmetric improvement \(\mathcal C^3\) drops; \(\mathcal C^1\) cancels in the sum. Thus this prescription recovers the native \(\Theta\) with its normalization \(1/(2a)\) and no free overall scale. If no directly matched lattice stress has been provided, defining it by these shells is already exact but does not realize the computational simplification intended by a direct bosonic O–T reader.

#949 physical comparison a8f4b4412fdca3f43097c42baced9ec4b06f1275, Matching blob 9c23f465cfcad44dbf2c060a7dcee0ae5415b5a1: explicit section 1 weights \(w=3,7/2\), six bilinears and twenty-four curvature-gluino fields; equation (7) provides separated matching after the actual bounded singleton changes U and retained hybrid prescription, not a new direct microscopic insertion guarantee. Contacts blob 4672fd94a4703353106bbe6690ebfc8e80f1a6c3 §4 states equality of pure thirty-field words and expressly excludes independently prescribed higher-field contacts. Neither comparison establishes an independent weight-four \(\Theta,O\) stencil match. To implement (B4) with direct weight-four lattice insertions one needs their common reading-map and finite normalization on the same physical trajectories, target native renormalized spin-(2,0) O and translation-normalized symmetric \(\Theta\), preservation of derivatives and separated support limits, and (33) including same-history low-field J normalization. A stress tensor satisfying conservation or a single integrated trace is not sufficient; a conserved improvement can change local pairings. Use the native symmetrized current-flux reconstruction or prove precise direct-stencil equivalence in the separated functional. If q and \(\Theta\) are consistently matched, coincident contact comparison is unnecessary for the separated test, but must be kept when comparing untested full momentum data.

Both correlators in (B4) are even, not necessarily pure gauge; \(\Theta\) includes gaugino contributions and R is fermionic bilinear. They are neutral under the explicitly centered integer-charge finite prescription if the stencils respect it; no net-index Fourier effect is implied by (B4). To evaluate them requires actual gauge-averaged two-point forms and error below the one-loop scale with common coupling normalization (companion RG memo). Existing free asymptotics and symbolic checks only establish normalization/sign and nonzero reader in the constructed theory. They do not establish the value, perturbative exactness or NP correction of \(\kappa\).

**Independent exact review.** The companion checker passed 62 symbolic identities in an independent Clifford representation. A global tempered Fourier transform is not necessary: off coincidence write the covariant R two-point function as δ F(s)+∂μ∂ν G(s), with s=x², G″=B/4 for coefficient B of xμxν and F=A−2G′. The polynomial differential identity kills the longitudinal term because the derivatives commute and the epsilon contraction is antisymmetric; hold on separated distributions. This gives the identical B4 ratio after moving derivatives to compact separated profiles, without constructing a 1/p² Fourier extension. All normalizations refer to the native Θ, not a new stress tensor.
