# Two fields per physical history suffice for a bounded signed Ward reading

Wilson–Majorana B08/C14, [Issue 107](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107), input [a06a448b](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/a06a448b90647972efd4cb203af4e7eb160e5e6b). Li Botao, human operator. OpenAI Codex. Use an original absolute-Pfaffian draw at $N=3t\ge36$, $|m|\le1/2592$ and finite $\beta>0$. Following the [November QCD prescription to multiply each mark by its own density](reflected_ward_poles.md), the Majorana target here is $Z_{\rm abs}^{-1}\int p_R e^{-\beta E}dU$ for the signed undivided row $p_R$, Wilson energy $E$ and product Haar probability $dU$. Here $Z_{\rm abs}=\int|p| e^{-\beta E}dU$, with oriented Pfaffian $p$. We construct an unbiased, bounded estimator from this one draw and one deterministic partner. This applies in particular when the [ordinary reflected estimator has divergent second moment](reflected_ward_poles.md).

**A positive domain in each cell.** Tile the physical torus by $3^4$ cells as in the [five-candidate conditional estimate](physical_ward_heat_baths.md#independent-one-link-wilson-conditional-laws). At each cell center choose the two spatial loops in planes $(+1,+2)$ and $(-1,+3)$ and the same two private links as in that proof. The total number of private links is $r=2N^4/81$, and no elementary plaquette contains two. Fix the exterior. The two projective loop holonomies in each cell are independent Haar $SO(3)$ coordinates under the product Haar reference: each is its own private link or its inverse, multiplied on both sides by fixed links and taken modulo the center. All other edges of those two loops are fixed.

In each cell let $v_1,v_2$ be the three-vector parts of the two positive-real-part fundamental lifts of the loop holonomies. Their two-by-two Gram matrix is $G$, with entries $G_{11}=|v_1|^2$, $G_{22}=|v_2|^2$ and $G_{12}=v_1\cdot v_2$. The square of the length of either vector has density $(2/\pi)\sqrt{u/(1-u)}$ on $(0,1)$ by the fundamental Haar radial density $2\sin^2\theta/\pi$, with $u=\sin^2\theta$. At fixed lengths the dot product is uniform between $-\sqrt{G_{11}G_{22}}$ and $\sqrt{G_{11}G_{22}}$ by independence of the two uniform axes. Hence the Gram density in the three entries is
$$
 \frac{2}{\pi^2\sqrt{(1-G_{11})(1-G_{22})}},\qquad G>0,\quad G_{11},G_{22}<1.
$$
Keep the direction of $v_1$ and the unit direction of the component of $v_2$ perpendicular to $v_1$. They are independent of the Gram entries and recover both vectors from $G$. For $0<s\le1$ the change $G\mapsto I-s(I-G)$ maps this domain bijectively onto its subset $G>(1-s)I$. Its volume Jacobian is $s^3$ and its density multiplier is $s^{-1}$. For one cell the Haar probability of $G>(1-s)I$ is therefore exactly $s^2$.

For an adjoint rotation with quaternion vector $v_i$, its squared discrepancy from the identity is $4(|v_i|^2I-v_iv_i^T)$. The largest eigenvalue of $v_1v_1^T+v_2v_2^T$ equals the largest eigenvalue of $G$. Thus the smallest eigenvalue of the sum of the two squared discrepancies equals $4\lambda_{\min}(G)$. On $G\succeq I/8$ it is at least $1/2$. For a spin-color section $\psi$, let $E_{\rm cell}$ be half the sum of squared internal covariant differences. Telescoping the two edge-disjoint four-link loops gives $|\psi(\mathrm{center})|\le4\sqrt{E_{\rm cell}}$.

Put $f(x)=|\psi(x)|$. Its scalar Neumann energy is at most $E_{\rm cell}$ by the reverse triangle inequality. On a path of three sites the half-Laplacian has eigenvalues $0,1/2,3/2$. The center has squared overlaps $1/3,0,2/3$ with their normalized eigenvectors. In four dimensions the gap is $1/2$. The diagonal at the center of the inverse on the space orthogonal to constants is
$$
 \frac{2}{243}\sum_{\substack{1\le j\le4\\\mathrm{excited\ axes}}}
        \binom4j\frac{2^j}{j}=\frac{208}{729}.
$$
Indeed $j$ axes in the $3/2$ eigenspace have total eigenvalue $3j/2$. Spectral Cauchy–Schwarz now bounds the difference between $f(\mathrm{center})$ and the cell mean by $\sqrt{208 E_{\rm cell}}/27$. The squared norm of the mean-zero part is at most $2E_{\rm cell}$ by the gap. Thus
$$
 \sum_{x\in\mathrm{cell}\;\mathrm{sites}} |\psi(x)|^2
 \le \left[2+81(4+\sqrt{208}/27)^2\right] E_{\rm cell}
 <1683 E_{\rm cell}<1728 E_{\rm cell}.
$$
If every cell lies in this Gram domain, dropping intercell bonds gives the global Wilson half-Laplacian floor $1/1728$. On the full mass cap the real part of the Dirac operator and hence its least singular value are bounded below by $a=1/1728-1/2592=1/5184$. Increasing the mass on this field connects to positive orientation without a zero. The antiperiodic seam contributes its original unitary sign along each path.

**Partner and center sums.** Let $R$ be the largest $1-\lambda_{\min}(G)$ over the $r/2$ cells. Rescaling all matrices $I-G$ by $s$ multiplies their joint measure by $s^r$ and sends $R$ to $sR$. It preserves their normalized directions $(I-G)/R$ and the two retained color directions per cell. Applying this scaling to arbitrary measurable sets of these directions proves $T=R^r$ is uniform on $[0,1]$ and independent of them. The Haar mass of the positive domain is $h=(7/8)^r$. From $T\ge h$ take $T'=h(1-T)/(1-h)$, and from $T<h$ take $T'=1-(1-h)T/h$. Rescale every $I-G$ by $(T'/T)^{1/r}$ and reconstruct both private links at the fixed exterior. In the outward step the new radius is below one, so every new $G$ remains positive, and both diagonal entries remain below one. The operation is an involution off Haar-null coordinate degeneracies. One field is in the positive domain. Its Haar Jacobian from outside to inside is $j=h/(1-h)$, and from inside to outside is $1/j$. The signs at the private links can be summed before applying this map.

Indeed each selected link occurs in six plaquettes, with no shared plaquette between selected links. Conditional on its projective value and the exterior, choose a fundamental lift and write $u_e$ for the sum of the six elementary half-traces at this lift. Each has modulus at most one. The signed lift $\epsilon_e=\pm1$ changes the relevant term of the Wilson exponent to $\beta\epsilon_e u_e$. All private signs are independent under this conditional law since $p$ depends only on the adjoint field. The reduced Wilson weight, up to a fixed exterior factor, is
$$
 w(U)=\prod_{e\;\mathrm{private\ links}}\cosh(\beta u_e).
$$
Write $\overline p_R(U)$ for the signed cofactor averaged over those signs with their Wilson probabilities. In each product of two fundamental clover leaves replace each odd power of $\epsilon_e$ by $\tanh(\beta u_e)$, and each even power by one. This evaluates the conditional mean with the four leaves, both sheets, thermal arcs, and original spin ordering. It uses the same adjoint propagator for all lifts. Reversing the center sign of a representative changes both $u_e$ and the associated odd clover sign, preserving the result.

Call the two projective fields $U_o,U_i$ in outside, inside order, irrespective of which member was supplied by the physical draw. Return
$$
 \frac{w(U_o)\overline p_R(U_o)+j w(U_i)\overline p_R(U_i)}
      {w(U_o)|p(U_o)|+j w(U_i)|p(U_i)|}.                                    \tag{1}
$$
Both fields use their own undivided cofactor and original Wilson exponent. On the null coordinate-degeneracy set one may return zero. With exterior and remaining angular variables fixed, integrating the physical density over the pair gives precisely the denominator of (1) times the outer Haar measure. Its cancellation leaves the signed row integral on both branches. Restoring the exterior proves the stated mean in $Z_{\rm abs}$ units.

For the [clipped row estimate](physical_clipped_source_locality.md) write $|p_R|\le M H_a$, with $H_a$ the product of the paired singular values clipped below at $a$. All singular values are at most nine. Modifying one selected link changes two off-diagonal blocks. Each is the tensor product of a rank-two Wilson spin projector with a difference of two $SO(3)$ rotations of rank at most two. Thus the rank change is at most eight per link. Interlacing changes the singular counting function by at most $8r$; integrate the clipped logarithm over $[a,9]$ and divide by two for paired multiplicity. This gives $H_a(U_o)\le (9/a)^{4r}|p(U_i)|$. On the inside $H_a=|p|$. Since $1\le w\le\cosh(6\beta)^r$, (1) has the deterministic bound
$$
 M\left[1+\frac{1-h}{h}(9/a)^{4r}\cosh(6\beta)^r\right].                 \tag{2}
$$
This is an all-moment bound at each cutoff. It grows with volume. The conditional heat-bath method has a smaller proved second-moment bound at large stiffness and uses additional Wilson draws.

For the physical numerator use independent draws for the two histories, recombine their bounded rows in both orders, and apply the original centered slopes. For the common reflection choose centers at temporal residue $c$ modulo three with $2c=t-1\pmod3$. Reflection permutes the cells and leaves the orientation of spatial loops fixed. It preserves the Gram-matrix rescaling, Wilson factors, and conditional distribution of each private sign. It also preserves both signed Pfaffians. The deterministic partner and conditional sign average therefore commute with reflection. Applying the diagonal projection to these bounded readings gives the same $P/Z_{\rm abs}^2$ and finite second moment. Conversion to signed vacuum units uses $(Z_{\rm abs}/Z_m)^2$. The size of (2) leaves the integrated lower-endpoint sign unresolved.

[Exact finite replay](check_reflected_ward_poles.py). Separate internal OpenAI Codex reviewer `transfer_review` derived the rank-eight bound, the projective Gram density and the centered Neumann estimate, and checked the Haar change of measure, center signs and time-reflection action. The coordinating author rederived the cell floor, which gives $a=1/5184$.
