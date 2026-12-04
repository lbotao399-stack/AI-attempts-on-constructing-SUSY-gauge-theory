# Smooth Majorana elimination through a crossing of box eigenvalues

Wilson–Majorana B08/C14, Issue 15. Li Botao, human operator. OpenAI Codex derivation, input `63c9bb5fb938efe24113a77712321af9530d0b98`. The mass is $m=-a$, with $0<a\le1/2592$ in lattice units. Keep the original gauge energy $E$, thermal spin seam, four-leaf clovers and source polynomial on the torus of side $N$, volume $V=N^4$. The November QCD lemma transports an arbitrary mark through an invertible eliminated block. The November chiral reading divides the transported mark by its partition under the stated test-family hypotheses. The calculation below implements those operations for the original oriented Majorana integral. [QCD, push, lines 67–78][qcd] · [SU(5), paid, lines 70–77][su5]

## Fast and retained integrals

Write $D=W-a+K$ for the Wilson matrix, with covariant half-Laplacian $W$ and skew-adjoint hopping part $K$. Use the direct sum $W_{\rm box}$ of internal Neumann bond forms on the [original four-dimensional boxes][boxes], with sides between $L=\lfloor a^{-1/2}\rfloor$ and $2L$, $N\ge2L$. They avoid the spin seam internally. Choose a real smooth function $f$ valued in $[0,1]$, equal to one on $[0,2]$ and zero on $[3,\infty)$. Extend it smoothly with compact support to negative arguments. On the unchanged site-spin-color space put
$$
 S=\sqrt{2a}\, f(W_{\rm box}/a),\qquad M=D+S^2,\qquad R=I-SM^{-1}S .
$$
The color functional calculus acts identically on the four spin components. Dividing by its value at $I$, write $p_D=\operatorname{Pf}(CD)/\operatorname{Pf} C$ for the original charge-normalized Pfaffian, and use the same convention for $M,R$. Since $W\ge W_{\rm box}$, the scalar bounds $x-a+2af(x/a)^2\ge a$ and $2(x-a)+2af(x/a)^2\ge0$ for $x\ge0$ give
$$
 \operatorname{Re}M\ge aI,\qquad
 I-R^\dagger R=S(M^{-1})^\dagger(M+M^\dagger-S^2)M^{-1}S\ge0 .
$$
The straight segment from $I$ to $M$ is accretive, charge compatible and $\gamma_5$-Hermitian, so its determinant stays real and positive. Its normalized continuous Pfaffian starts at one and stays positive. With $C$ the original unitary charge matrix, eliminate the lower or the upper block of the same skew matrix:
$$
 \begin{pmatrix}CM&CS\\ CS&C\end{pmatrix}
 \quad\Longrightarrow\quad p_D=p_M p_R,\qquad p_M>0,\quad |p_R|\le1 .
$$
The lower elimination merely integrates a unit-normalized auxiliary Gaussian. In the upper elimination the old gluino is the fast Gaussian variable minus $M^{-1}S$ times the auxiliary gluino. Substitute this into every ordered occurrence of the old gluino and contract its fast pairs with $(CM)^{-1}$. All remaining Berezin coefficients of $CR$, including saturated ones at a zero, stay in their original order. This proves the marked identity for every polynomial before gauge integration. On $\ker S$ the auxiliary field is a decoupled identity Gaussian; the shifted source uses only $\operatorname{ran}S$. The heat-trace estimate at time $L^2$ in [the box calculation][boxes] bounds the spin-color rank on each box by one absolute integer, denoted by $r$. The ambient formula uses the same field space across every change in this rank.

For real gauge links, each factor is smooth through eigenvalue crossings. Indeed the Fourier integral for smooth compactly supported $f$ and Duhamel differentiation of $\exp(iuW_{\rm box}/a)$ converge with every fixed number of derivatives. For one or two ordered unit link derivatives, $S^2$ has operator bounds $C$ and $C/a$ respectively, since the original first two stencil derivatives are bounded.

For site sets at periodic graph distance $d$, the block of $M^{-1}$ between them has norm at most $(2/a)e^{-ad/128}$. Conjugate by the exponential of $\theta=a/128$ times the site distance to the source set. The eight directed Wilson hops change by at most $8(e^\theta-1)$ in total. On a box the distance oscillates by at most $8L$; rescale the weight to have minimum one there. Writing the conjugated lift minus the lift as two terms, its norm is at most $4a(e^{8L\theta}-1)$. The total is less than $a/2$, using $e^u-1\le2u$ for $0\le u\le1/2$ and $aL\le\sqrt a$. Inverting the perturbed matrix gives the bound. It uses distances in lattice sites.

## A positive sampling weight for the original numerator

For the exact finite factorization a short period with $N<2L$ may use a single open box per axis, omitting its periodic closing bonds from the Neumann form. The inequalities for $M,R$ and the following estimator then apply also to the first required period $N=36$. All periodic hopping bonds and the physical seam are still in $D$.

Write $F_j(D)$ for the product of the largest $6V-j$ singular pairs. On every gauge field, for all $0\le j\le6V$,
$$
 t^j F_j(D)\le p_M,\qquad t=2a/(1+\sqrt2).
$$
To see this, fix $M$ and diagonalize the positive contraction $S^2/(2a)$. For two isometries $X,Y$ with $k$ columns, form the bordered determinant with block rows $(M-S^2,X)$ and $(Y^\dagger,0)$. As a function of the eigenvalues of $S^2/(2a)$ this determinant is affine in each eigenvalue separately: varying one changes the matrix by a rank-one update. Consequently it is the convex interpolation of the bordered determinants obtained by replacing the eigenvalues individually by zero or one. Each vertex gives an orthogonal projection and satisfies the [sharp accretive border bound](sharp_accretive_clip.md), since the hypothesis $\operatorname{Re}M\ge aI$ holds for the same fixed $M$. Thus the modulus of every border is at most $t^{-k}|\det M|$. Take the omitted singular frames, put $k=2j$ and take square roots. The interpolation uses ordinary matrix determinants at the vertices and makes no charge-compatibility assumption on their projections.

On the positive gauge probability with density $p_M e^{-\beta E}/Z_M$, evaluate each original one-history row $A_D/p_M$ by the doubled integral. For a raw unit two-row insertion its absolute value is at most $1/t$, through every zero of $p_D$. The full spatial and spin sums restore their original coefficients. For the two columns $\tau,s$ of the original mixing and supercurrent rows, take the determinant of **their separately integrated means**. Multiplying by $(Z_M/Z_m)^2>0$ gives the original signed-vacuum numerator. Thus its sign can be tested without a division by an estimated average Pfaffian sign. A rigorous margin for that determinant of means under this positive probability is still required.

## Original signed normalization

Let $H_a$ be the product of $\max(a,\sigma)$ over the $6V$ singular pairs of $D$, with each pair included once. Under the positive law proportional to $H_a e^{-\beta E}$, call a box bad if its lowest Neumann eigenvalue is at most $3a$. Even conditional on all links outside its internal bonds, its probability is bounded by
$$
 q=C(2L)^4a^{-1}\exp\!\left[-c a^{-2}
            \log\frac1{C(1+\beta)a}\right]
 \qquad (C(1+\beta)a\le1/2).
$$
Here and below $c,C$ are positive constants independent of volume and mass. To verify the boundary correction in the [marked kinetic estimate][kinetic], apply its superlevel-set calculation with $u=3a$ to the internal bonds. It gives a connected set of $k$ sites with at most $16\sqrt u\,k$ internal boundary edges and total internal squared angular error at most $8uk$. In each coordinate direction a full line costs at least $L$ sites, and an occupied partial line has an internal boundary edge. The sum of the four projection sizes is at most $4k/L+16\sqrt u\,k$ and at least $4k^{3/4}$ by Loomis–Whitney. Thus $k\ge(2+4\sqrt3)^{-4}a^{-2}$. Edges leaving the ambient box number at most twice this sum of projection sizes. Removing the internal boundary and a spanning tree leaves at least $(3-4/L-24\sqrt u)k+1>2k$ internal edges. The one-link angular density under $H_a$ is at most $C(1+\beta)$ even conditional on the other links, by the [clipped one-link bound][clip]. Freezing the tree, the sphere net at chord scale $\sqrt u$ has at most $u^{-1}C^k$ admissible assignments after the tree energy cost. The conditional Gaussian chord factor on each of $2k$ other edges costs at most $C(1+\beta)u$ by integration over the sphere. Paying the rounded angular error costs $e^{48k}$. At most $(2L)^4 8^{2(k-1)}$ walks generate connected sets of size $k$. Summing gives the stated $q$ with absolute constants. Since other boxes' bad events depend only on exterior links, the probability of $h$ prescribed bad boxes is at most $q^h$.

For $2j$ orthonormal external rows, denote the undivided Berezin coefficient by $A_D$ or $A_M$ with the original charge orientation. If there are $h$ bad boxes, at most $rh/2$ skew pairs in $CS^2$ are active. Expand that quadratic insertion in its orthonormal skew-pair basis. Each inserted pair costs at most $2a$ and each complementary coefficient with $k$ extra pairs is bounded by $a^{-(j+k)}H_a$. This also holds for nonorthogonal combined lists of unit rows by their Gram volume. On fields with $h=0$ all inserted terms vanish. Consequently
$$
 |A_M-A_D|\le a^{-j}H_a(3^{rh/2}-1),\qquad |A_D|\le a^{-j}H_a .
$$
Expanding $3^{rh/2}$ as a product of box factors and applying the joint probability bound gives an integrated error in units of the clipped partition of at most $a^{-j}[(1+(3^{r/2}-1)q)^{V/L^4}-1]$. Take $a=b/\beta$, $\beta=4\log N$, $3\mid N$, for sufficiently small fixed $b>0$. The bracket is at most $e^{-c_b\beta^2}$ for sufficiently large $N$, with $c_b>0$. The [clipped normalization][clip] gives the same exponential control of the clipped-to-signed vacuum ratio. In particular, writing $Z_M,Z_m$ for the two integrated vacua, the following bounds hold with a possibly smaller $c_b$:
$$
 \left|Z_M/Z_m-1\right|\le e^{-c_b\beta^2},\qquad
 \int e^{-\beta E}\left|A_M/Z_M-A_D/Z_m\right|\,dU
       \le a^{-j}e^{-c_b\beta^2}.
$$
Here $dU$ is product probability Haar. The second bound follows by adding and subtracting $A_D/Z_M$. The inequalities allow gauge-dependent orthonormal rows, and their absolute bounds hold simultaneously after multiplying by $a^j$ and taking the pointwise supremum. External row norms and finite sums restore the clover coefficients. Independent histories tensorize by telescoping the two products.

## Ordered global supersymmetry variations

The difference of the two fermion actions is the physical quadratic insertion $\tfrac12\langle\chi,CS^2\chi\rangle$. Take either of the two ordered original rigid variations with their independent commuting four-component ghosts and their thermal seam, as in [the original Ward calculation][ghost]. After one or two variations each term contains $S^2$ or one of its first two real link derivatives. All vanish when every box has spectrum strictly above $3a$. The remaining factors are the bounded-degree clover, link and gluino insertions of that calculation. Use fixed Grassmann degree and physically smeared tests whose coefficient absolute sum grows at most polynomially in $N,1/a$, with bounded ghost components. Each varied expression again has a polynomial absolute coefficient sum. This follows for the added matrix from its just-proved derivative bounds; differentiating a gluino uses the original local field variation. For a fixed word each term has bounded external Grassmann degree. The preceding cofactor bound under $D$, or the bound $a^{-j}H_a3^{rh/2}$ under $M$, integrated over $h>0$, costs at most a polynomial times $e^{-c_b\beta^2}$. Indeed $\mathbb E[3^{rh/2}\mathbf1_{h>0}]\le \mathbb E[3^{rh/2}-1]+(V/L^4)q$. The polynomial is absorbed by decreasing $c_b$. This controls the added action insertion and its ordered variations in signed-vacuum units. The bulk Wilson supersymmetry variation, including its seam and contacts, remains in the physical Ward equation.

[Fixed lower endpoint](smooth_box_endpoint.md) · [Positive sampling pressure](smooth_box_pressure.md) · [Exact replay](verify_smooth_box_ward.py) · [Separate Codex review](smooth_box_ward_review.md)

[boxes]: local_fast_pfaffian.md
[clip]: clipped_slice_normalization.md
[kinetic]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7edf83203d21f2ba98f3566d86c5d56dca80c5e4/n1/research/openai_november_reproduction_20261201/majorana_elimination/marked_kinetic_lower_tail.md
[qcd]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/QCD/Grass/Schur.lean#L67-L78
[su5]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/Marked/Journey/Roll.lean#L70-L77
[ghost]: susy_cutoff_boundary.md
