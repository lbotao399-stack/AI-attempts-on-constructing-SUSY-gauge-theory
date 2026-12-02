# Comparing two positive samplers at the fixed negative Ward endpoint

Wilson–Majorana B08/C14, [Issue 107][issue]. Human operator Li Botao. OpenAI Codex calculation. Keep the complete [November massive-QCD marked shear][qcd] and the partition in the [SU(5) marked reading][su5]. Take $N\ge36$, $3\mid N$, $V=N^4$, $\beta=4\log N$ and the original thermal mass $m=-d$, $0<d_0\le d\le1/2592$. This includes the declared lower endpoint at $d=1/2592$.

Use the [regular reference][reference] with its original smooth adjoint-curvature mask, support $S$, sitewise scalar $P=JJ^\dagger\succeq0$, Hermitian $H=\gamma_5D_m$ and $G=H+iP$. The uniform singular floor of $G$ is $g=d/[4(10+V_{\max})]$, with $V_{\max}$ the curvature bound in the [fixed-mass reduction][reduction]. The regular reference magnitude is $|p_*|=|\det G|^{1/2}$. Write $H_g$ for the product of $\max(g,|\lambda|)$ with one factor for every original Majorana eigenvalue pair of $H$. Then on **every** configuration,
$$
 1\le\frac{|p_*|}{H_g}\le(10/g)^{6|S|}.                                \tag{1}
$$

Indeed take an isometry onto eigenvectors for the $j$ largest absolute eigenvalues of $H$. Write $H_j,P_j$ for the two Hermitian compressions, with $P_j\succeq0$. If $H_j$ is invertible, then
$$
 \frac{|\det(H_j+iP_j)|}{|\det H_j|}
 =|\det(I+i P_j^{1/2}H_j^{-1}P_j^{1/2})|\ge1.
$$
The last matrix is the identity plus $i$ times a Hermitian matrix. If $H_j$ is singular the determinant lower bound holds directly. The modulus of the determinant of the compression of $G$ is at most the product of its $j$ largest singular values by the exterior-power norm. Hence those $j$ singular values dominate the product of the $j$ largest $|\lambda|$ of $H$ for **every** $j$. Choose $j$ to count $|\lambda|>g$ with complex multiplicity. All other singular values of $G$ are at least $g$. Taking square roots proves the lower bound, including $j=0$. For the upper bound the singular-value counting functions of $G$ and $H$ differ by at most $\operatorname{rank}P\le12|S|$ by the singular-value min-max principle. Integrate their difference against $dx/x$ on $[g,10]$ and divide by two. Both operator norms are at most ten. This proves (1). A diagonal physical zero pair tilted by exactly $ig$ with every other pair unchanged and above $g$ gives equality on the lower side.

Let $Z_*$ and $Z_{H_g}$ integrate these respective weights with the original Wilson gauge density. The [active-site bound (2)][reference] gives $\mathbb E_*|S|\le C_{d_0} V/\beta^2$ under the normalized $|p_*|$ law. Jensen's inequality and (1) give
$$
 0\le\log\frac{Z_*}{Z_{H_g}}
 =-\log\mathbb E_*\frac{H_g}{|p_*|}
 \le \mathbb E_*\log\frac{|p_*|}{H_g}
 \le 6\log(10/g)\,\mathbb E_*|S|
 \le C_{d_0}\frac{V}{\beta^2}.                                         \tag{2}
$$
The normalized density of the clipped law relative to the regular law is thus at most $\exp(C_{d_0}V/\beta^2)$. Also their relative entropies in both directions are at most $C_{d_0}V/\beta^2$. In the regular-to-clipped direction subtract (2)'s log partition ratio from the expectation of the log weight ratio. In the reverse direction the pointwise log weight ratio is nonpositive and (2) bounds the partition term.

For every $2l$ orthonormal marked rows $R$ let $p_R$ be their original signed, undivided coefficient, including its polynomial value at a singular field. The complementary singular-product bound gives the single deterministic envelope
$$
 \max_{0\le l\le6V}\sup_{RR^\dagger=I_{2l}}g^l|p_R|/|p_*|\le H_g/|p_*|\le1.
$$
It holds for the vacuum, all saturated coefficients and field-dependent orthonormal tests. The earlier [odd-source estimate][odd] gives spatial decay for separated odd regions. For the B08 sign both independent gauge histories use the same positive reference and the exact original signed cofactor. Equation (2) bounds only the change from the regular to the clipped positive partition. The [fixed-endpoint normalization lower bound][cost] against the absolute physical Pfaffian and the unresolved integrated Ward margin still apply.

## Rejection cost at the required endpoint

At $d=d_0=1/2592$ equation (2) has a lower bound growing faster than $N$. Let $L$ count the maximum number of plaquettes entering the original curvature mask. Then for a constant $c_d>0$ and all sufficiently large admitted $N$,
$$
 c_d N^{4-3d_0^2/(10^6 L)}
 \ \le\ \log(Z_*/Z_{H_g})\ \le C_d N^4/\beta^2 .                       \tag{3}
$$
The expected number of independent regular-reference proposals for one exact accept with probability $H_g/|p_*|$ is $Z_*/Z_{H_g}$.

At zero spectral parameter the calculation establishing $g$ has slack. For a unit vector $v$, put $s=\|Gv\|$. At $s\le1$ the same proof gives $\langle P\rangle_v\le s$, $\|Hv\|^2\le4s$ and $\langle\Re D_0\rangle_v\ge d-s$. Inserting these into the original Wilson square gives
$$
 (6+V_{\max})s\ge d^2+2(1-d)d-d_0/2>d .
$$
This proves the stronger floor $4g$ also when $s>1$. The proof of (1) at this floor gives $(4g)^l|p_R|/|p_*|\le1$ on all orthonormal rows. On the other hand, with $D=iJ^\dagger G^{-1}J$ the reduced matrix of the [odd-source calculation][odd], put $s_{\rm red}=\operatorname{Tr}(D^\dagger D)/2$. Its outer-disk proof gives for the same rows, **without any separation assumption**,
$$
 |p_R|/|p_*|\le (4e^{5/4}/(4g))^l e^{-7s_{\rm red}/32}.
$$
Indeed at most $2^{2l}$ subsets of sources meet the active columns, each pair costs $(4g)^{-1}$, and equation (2) of that proof gives $e^{5l/4-7s_{\rm red}/32}$ through every kernel. The bound on the outer circle holds at one by the maximum principle. Combine the two estimates geometrically with weight $\theta=\log(4)/\log(4e^{5/4})$ on the second. Maximizing $g^l|p_R|$ over degrees and frames gives **exactly** $H_g$ by taking the omitted physical singular pairs below $g$ in the unitary skew frame. Thus
$$
 \log(|p_*|/H_g)\ge (7\theta/32)s_{\rm red}.
$$

Take $\sin h=d_0/(4000\sqrt L)$ with $0<h<10^{-3}$ and let $M$ count the positive $1,2$ plaquettes whose fundamental eigenphase distance to the center is at least $h$. The mask threshold is met since $4\cdot10^6 L\sin^2h=d_0^2/4$. The twelve columns at each such root give $s_{\rm red}\ge6M/33$ by [equation (2) of the curvature calculation][cost]. Under the clipped law, freeze every link except the first edge of one face. For any replacement on that edge the rank change of $D_m$ is at most 24. Integrating singular-value counts as above gives $H_g(U)/H_g(U')\le(9/g)^{12}$.

From a face at distance $<h$ of the center multiply this edge on the left by one of two fixed opposite rotations with eigenphase $2h$. Both move the face to distance $>h$ by the triangle inequality on $SU(2)/\{\pm I\}$. Among the two choose the sign with nonpositive Wilson sine contribution; the increase of $E$ is then at most $6(1-\cos(2h))$. On each sign class this is a fixed Haar change of variables. The two image integrals are each bounded by the noncentral integral. Thus, conditional on every exterior, the noncentral probability is at least
$$
 [1+2(9/g)^{12} e^{6\beta(1-\cos(2h))}]^{-1}.
$$
Summing over all $V$ designated faces and applying Jensen under the clipped law proves (3), because $24(1-\cos(2h))=48\sin^2h=3d_0^2/(10^6 L)$. This is a cost for this specific full-field rejection step.

## A finite-range sampling weight at fixed negative mass

For $x\in[g^2,100]$ use the polynomial
$$
 L_n(x)=\log100-\sum_{\substack{1\le j\le n\\\mathrm{logarithm\ orders}}}
                (1-x/100)^j/j .
$$
It obeys $0\le L_n(x)-\log x\le(1-g^2/100)^{n+1}/[(n+1)g^2/100]$ and $0\le L'_n(x)=[1-(1-x/100)^n]/x\le g^{-2}$. Take $n=\lceil(100/g^2)(2\beta^2+\log(12V))\rceil$ and use the positive weight $\exp[\tfrac14\operatorname{Tr} L_n(G^\dagger G)]$. Its log lies between $\log|p_*|$ and $\log|p_*|+e^{-2\beta^2}$ uniformly even at a physical zero. The trace sums gauge-invariant terms of radius at most $2n$ plus the fixed mask radius. A unit-speed rotation of a link changes $G^\dagger G$ with a derivative of bounded rank and trace norm at fixed $d_0$. The displayed derivative bound gives a cutoff-independent one-link force for the polynomial correction to the Wilson action. This finite-range weight dominates every clipped marked degree and satisfies the same two partition bounds up to the stated logarithmic error. The [sparse bordered Pfaffian][reduction] still evaluates the original signs.

[Exact determinant and zero-pair checks](check_tilted_clipped_endpoint.py). Distinct internal OpenAI Codex reviewer `transfer_review` checked the singular-product domination and supplied the compression proof and the expectation estimate (2). The same reviewer derived the strict subfloor interpolation and verified the one-link Jensen proof of (3).

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[qcd]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/QCD/Grass/Schur.lean#L57-L78
[su5]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/Marked/Journey/Roll.lean#L70-L77
[reference]: regular_reference_ward_moments.md
[reduction]: sparse_wilson_majorana_endpoint.md
[odd]: saturated_odd_source_locality.md
[cost]: curvature_reference_normalization_cost.md
[log]: local_positive_gauge_action.md
