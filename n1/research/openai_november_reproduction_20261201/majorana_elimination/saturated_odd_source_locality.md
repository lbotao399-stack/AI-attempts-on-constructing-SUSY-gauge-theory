# The saturated Majorana source at separated odd insertions

Li Botao, human operator. OpenAI Codex, Wilson–Majorana B08/C14, [Issue 107][issue], input [f9682fff][input]. The November QCD [Grassmann shear, `push`][qcd] preserves the complete insertion when eliminating an invertible block. Use its [ordered Majorana border, equation (2)](sparse_wilson_majorana_endpoint.md) and the [reduced unitary, equation (4)](anchored_wilson_majorana_phase.md). On the original $N^4$ torus take $N=3t\ge36$, $\beta=4\log N$, and $m=-d$ with $0<d_0\le d\le1/2592$. Use the curvature-only mask of [the regular reference](regular_reference_ward_moments.md). Each estimate below is pointwise in the original links and retains the antiperiodic spin seam.

Write $p_R$ for the undivided Pfaffian coefficient with the ordered $2k$ physical rows of $R$. Let an odd number of rows be supported on each of two site sets at periodic graph distance $L>0$. The scalar $p_*=\operatorname{Pf}(A_*)/\operatorname{Pf}C$ is the regular vacuum with $A_*=C\gamma_5 G$, $G=H+iJJ^\dagger$. The real site inclusion $J$ carries the original mask weights. For any uniform floor $0<g\le1$ of the smallest singular value of $G$, the estimate is
$$
 |p_R|\ \le\ |p_*|\exp\!\left[-\frac{7}{64}\operatorname{Tr}(D^\dagger D)\right]
       (C/g)^k\,\sqrt{\det(RR^\dagger)}\,
       \exp\!\left[-\frac{\log(5/4)}{\log(5/2)}\log(1+g/64)L\right],
 \qquad D=iJ^\dagger G^{-1}J .                                        \tag{1}
$$
Here $C$ is absolute. The curvature-only reference supplies $g=d/[4(10+V_{\max})]$. The same argument applies to other real site weights $0\le JJ^\dagger\le I$ with their own proved floor. The [previous saturated cut](higher_odd_saturated_active_cut.md) required the active components near the two supports to be disconnected. Equation (1) includes every active geometry.

## An entire continuation of the ordered border

On the active sites $B=iC\gamma_5$ is unitary skew. The physical active block is $K=-(I-D)B^{-1}$ and $I-2D$ is unitary. Thus $D$ is normal, $D^\dagger D=\operatorname{Re}D$, and each eigenvalue $q$ satisfies $|q|\le1$, $\operatorname{Re}q=|q|^2$. Continue only the active block to $K(z)=-(I-zD)B^{-1}$, leaving the upper source block $u=J^TA_*^{-1}R^T$ and the lower source block $F=RA_*^{-1}R^T$ fixed. Both $K(0)$ and $K(1)$ are skew, hence so is $K(z)$ for complex $z$. The ratio $\operatorname{Pf}K(z)/\operatorname{Pf}K(0)$ equals one at zero and squares to $\det(I-zD)$. Each nonzero eigenvalue has even multiplicity by its root order. Zero has even multiplicity by the even dimension. Write $q_j$ once per pair and put $S=\operatorname{Tr}(D^\dagger D)/2$. Then
$$
 \frac{\operatorname{Pf}K(z)}{\operatorname{Pf}K(0)}
 =\prod_{j\ \mathrm{pairs}}(1-zq_j),\qquad
 S=\sum_{j\ \mathrm{pairs}}|q_j|^2=\operatorname{Re}\operatorname{Tr}(D)/2 .
$$
The unit modulus factor $\operatorname{Pf}K(0)$ keeps the original orientation. Multiply the whole reduced border divided by this factor by $\exp((z-1)\operatorname{Tr}(D)/2)$. The resulting entire function at $z=1$ equals $p_R/p_*$, including at physical zeros.

Put $r=5/4$ and $\kappa=1-r^2/2=7/32$. For $|z|\le r$ the singular values of $K(z)$ are the $|1-zq_j|$, each repeated twice, by normality and the unitary right factor. A border of $2h$ active source columns with zero source block is bounded in modulus by their exterior volume times the product of the largest $\dim(K)/2-h$ paired singular values. Indeed a unitary congruence adapted to the column span gives the complementary compression. Its determinant is bounded by the product of the largest $\dim(K)-2h$ singular values, by the exterior-power norm. Dependent columns or too many columns give zero. With $I$ the list of omitted pairs, $\log|1-w|\le-\operatorname{Re}w+|w|^2/2$ gives
$$
 \left|\exp((z-1)\operatorname{Tr}(D)/2)\right|
 \prod_{j\notin I}|1-zq_j|
 \le \exp\!\left[-S+rh+\tfrac12 r^2 S\right]
 =e^{rh-\kappa S}.                                                     \tag{2}
$$
This bound continues through all zeros. In particular it applies with $h=0$ to the vacuum.

Orthonormalize the rows separately on the two regions. The absolute multiplier to restore the original rows is $\sqrt{\det(RR^\dagger)}$ since the regions are disjoint. A linear dependence gives a zero coefficient. With orthonormal rows $\|F\|\le1/g$. The identities
$$
 -\operatorname{Im}G^{-1}=G^{-1}JJ^\dagger G^{-\dagger}
                          =G^{-\dagger}JJ^\dagger G^{-1}
$$
give $\|G^{-1}J\|,\|J^\dagger G^{-1}\|\le g^{-1/2}$ and hence $\|u\|\le g^{-1/2}$. Expand the ordered border over the even subsets of source slots attached to active columns. A subset of size $2h$ costs at most $g^{-h}$ for its exterior volume, $g^{-(k-h)}$ for the remaining regular Pfaffian, and the factor in (2). At most $2^{2k}$ subsets contribute. The outer circle therefore costs $(4e^r/g)^k e^{-\kappa S}$.

## The inner disk and the physical value

Weight sites by $T(x)=\exp(\alpha\,\mathrm{dist}(x,\mathcal A))$ for either source region $\mathcal A$, with $\alpha=\log(1+g/64)$. Use its restriction on active coordinates. Only the eight nearest-neighbor hops change, so $TGT^{-1}=G+E$ with $\|E\|\le8(e^\alpha-1)=g/8$. The resolvent identity gives
$$
 \|(G+E)^{-1}\|\le 8/(7g),\qquad
 \|(G+E)^{-1}J\|,\ \|J^\dagger(G+E)^{-1}\|\le 8/(7\sqrt g),
 \qquad \|TDT^{-1}-D\|\le 1/7 .
$$
For the last inequality use $J^\dagger(G+E)^{-1}E G^{-1}J$. The weight commutes with all local spin matrices and masks. On $|z|\le1/2$ the weighted inverse of $I-zD$ has norm at most $7/3$. The reduced source Schur complement is the compression by $R,R^T$ of
$$
 A_*^{-1}-A_*^{-1}J K(z)^{-1}J^T A_*^{-1}.
$$
It has norm at most $C/g$ before and after distance weighting on the physical lattice. Indeed $K(z)^{-1}=-B(I-zD)^{-1}$ and each end of its contribution costs at most $8/(7\sqrt g)$, using the onsite charge intertwiner at $J$. Thus the cross block between the two orthonormal row sets has norm at most $(C/g)e^{-\alpha L}$ in both directions.

Erase this cross block and its skew transpose. Both diagonal blocks have odd dimension, so their joint Pfaffian vanishes. On the straight segment restoring the cross block each matrix norm is at most $C/g$ by convexity and compression. Its Pfaffian derivative in direction $M$ is bounded by $k(C/g)^{k-1}\|M\|$, by the paired singular-value bound on the skew comatrix and trace duality, also at singular matrices by polynomial continuation. This gives $(C/g)^k e^{-\alpha L}$ after increasing the absolute $C$. The inner vacuum factor costs at most $e^{-\kappa S}$ by (2). Hadamard's three-circle inequality between $1/2$, $1$ and $5/4$ gives (1), with inner weight $\log(5/4)/\log(5/2)$. An empty active set has the same proof with unit vacuum factor and zero active term.

## The two physical Ward histories

Use the original six raw rows and the translations in [equations (3)–(5) of the reference proof](regular_reference_ward_moments.md). After sharing the spatial factor $N^{-3}$, each clover–gluino row has norm at most an absolute constant. The clover may use neighboring links while its gluino lies on its own slice. At each translated lag $t,t-1,t+1$, the periodic distance is at least $t-1$. All original spin projections, centered differences and both antiperiodic arcs are retained. Let $c_{d_0}>0$ be the smallest rate in (1) on the fixed mass interval. Each one-history row divided by $|p_*|$ is bounded by $C_{d_0}e^{-\kappa S-c_{d_0}(t-1)}$. For either original ordered Ward determinant, the raw kernel on two independent histories in $Z_*^2$ units is bounded by $C_{d_0}e^{-2c_{d_0}(t-1)}$. Its variance, also after symmetrizing history order, is at most $C_{d_0}e^{-4c_{d_0}(t-1)}$. The same bounds hold using positive weight $e^{-\beta E}|p_*|e^{-\kappa S}$ and its own partition in place of $e^{-\beta E}|p_*|$ and $Z_*$. The original numerator sign is the sign of the corresponding mean. The [normalization cost](curvature_reference_normalization_cost.md) quantifies the loss against the original absolute vacuum.

[Exact matrix replay](check_saturated_odd_source_locality.py). Distinct AI scope review by OpenAI Codex `transfer_review` on spectral pairing, singular compressions, distance conjugation, both physical clock histories and normalization.

[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/f9682fffec94120e872d8a8b2dae412216f7f7ec
[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[qcd]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/QCD/Grass/Schur.lean#L57-L78
