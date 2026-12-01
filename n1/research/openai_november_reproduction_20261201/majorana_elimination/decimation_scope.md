# Scope review of the bare ratio-three coordinate decimation

OpenAI Codex, independent calculation. On a four-dimensional thermal Wilson torus with every extent divisible by three, let $H$ contain the sites whose four coordinates are multiples of three, and let $E$ be its complement. Write $D_E$ for the site-principal compression of the bare Wilson matrix at real mass $m$.

**Sharp comparison.** The positive ground vector for the scalar periodic half-Laplacian killed on $H$ extends from a period-three cell. On the shell with $j$ nonzero coordinate residues it solves the four-shell eigenvalue equation with matrix

$$
\begin{pmatrix}
7/2&-3&0&0\\-1&3&-2&0\\0&-3/2&5/2&-1\\0&0&-2&2
\end{pmatrix}.
$$

Each nonzero coordinate has one step to zero and one to the same shell. Each zero coordinate has two steps to the next shell. The shell weights are $\binom4j2^j$, $1\le j\le4$, making this matrix self-adjoint. Its positive ground vector extends to a positive eigenvector on the full connected complement. Four times its characteristic polynomial is

$$
4t^4-44t^3+147t^2-147t+6.
$$

At shift $1/24$ the four leading principal minors are $83/24,4165/576,102311/13824,10537/331776$. At shift $1/23$ the determinant is $-8187/279841$. The least root $\lambda$ therefore lies in $(1/24,1/23)$. Extending by zero on $H$ and taking site norms contracts each covariant bond difference. Consequently $\operatorname{Re}D_E\ge(m+\lambda)I$. A flat temporal seam holonomy $\operatorname{diag}(i,-i)$ has adjoint eigenvalue $-1$ on transverse color, cancelling the spin seam and realizing equality for the scalar ground vector times that color and constant spin. [Separate sharp-gap calculation](decimation_review.md)

**Local logarithm at the original orientation.** Put $h=m+\lambda>0$. For a fine graph distance $d$ and $a=\log(1+h/8)$, multiplication by $e^{af}$, where $f$ is real and 1-Lipschitz, changes each axial Wilson hop by an operator of norm at most $e^a-1$. The two opposite shifts act in orthogonal complementary spin projector spaces. The four axes therefore cost at most $h/2$. For any site-principal compression $D_Q$, $Q\subset E$, and sets $X,Y\subset Q$, taking $f$ to be the distance to $Y$ gives

$$
\|\mathbf1_X(D_Q+sI)^{-1}\mathbf1_Y\|
\le \frac{2e^{-a d(X,Y)}}{h+s},\qquad s\ge0.
$$

The per-site log density is $\tfrac12\operatorname{tr}_{12}(\log D_E)_{xx}$, with principal logarithm and spin-color trace. The total is the log of the original charge-oriented factor $\operatorname{Pf}(C_ED_E)/\operatorname{Pf}(C_E)$ by the accretive homotopy to the identity. Site traces are real by sitewise $\gamma_5$-Hermiticity. Put $Q=E\cap B_R(x)$, with $B_R(x)$ the closed fine-distance ball of integer radius $R$. The difference of the two diagonal resolvents factors through the inside and outside ends of boundary bonds, at distances $R$ and $R+1$ from $x$. The off-diagonal boundary block has norm at most four. Its product with the two resolvents consequently has norm at most $16e^{-a(2R+1)}/(h+s)^2$. Integrating over $s\ge0$ gives

$$
\left|\tfrac12\operatorname{tr}_{12}\big[(\log D_E)_{xx}-(\log D_Q)_{xx}\big]\right|
\le \frac{96}{h}e^{-a(2R+1)}.
$$

The constant is independent of the number of boundary bonds, torus volume and background. The full field dependence within each ball uses the original links with both endpoints inside.

**Sources and criterion.** Order the skew matrix $CD$ by $(E,H)$, with diagonal blocks $A_E,A_H$ and upper-right block $B$. For the triangular substitution with upper-right block $-A_E^{-1}B$ and identity diagonal, the transformed diagonal blocks are $A_E$ and $A_H+B^TA_E^{-1}B$; the mixed block vanishes. Every source row becomes $(s_E,s_H-s_EA_E^{-1}B)$. The eliminated Gaussian gives its contact contractions before the retained integration. This polynomial identity holds at every zero of the retained Pfaffian. The actual October scheme already proves positive, local, source-preserving elimination for its averaged lift and a connected-support estimate for its bare far determinant. [Two-level elimination](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/averaged_gap/anchor_complement.md) · [Connected far determinant](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_route_20261125/w2_fermion_block/determinant_rep/connected_far_determinant.md)

C14 still requires a uniform physical-resolution source estimate under the integrated and critically tuned normalized gauge law. The proposed coordinate step leaves the distribution of the retained singular sectors and their signed normalization uncontrolled. C16 still requires a solution of the interacting relevant and marginal recursion with fixed physical data, a remainder estimate and admissibility of the solution. The sharp gap and log-density estimate carry zero additional milestone points. [Criterion text](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_route_20261125/w2_fermion_block/criterion_scope_review.md)
