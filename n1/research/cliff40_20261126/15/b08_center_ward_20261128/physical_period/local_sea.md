# A finite-range replacement for the complete signed sea under the October gauge push

Issue 149, Wilson–Majorana B08.3. Input `f9217440b372fd8491032c0b62f4203ef662f6ef`. Human operator Li Botao, calculation by OpenAI Codex. Use the good spatial set, mass interval, inverse bound $1/h$ and exceptional probability $\varepsilon$ of the [temporal marginal theorem](temporal_marginal.md). The proof below also applies on a specified certified spatial field with $h=m+g>0$ and $\varepsilon=0$. Let $V=N^4$. We retain the same Majorana measure, bare mass, spin seam, physical rows and Wilson action.

### Vacuum density

On the good set the oriented Pfaffian $P_m=\operatorname{Pf}(CD_m)/\operatorname{Pf}C$ is positive. For $H=D_m^\dagger D_m$ and $M=8+1/2592$, the spectral interval is $[h^2,M^2]$. The upper bound follows by summing the four norm-one directional hops in the original stencil. With $r=(M-h)/(M+h)$ and $t=(2x-M^2-h^2)/(M^2-h^2)$, the identities $x=(M+h)^2(1+2rt+r^2)/4$ and $T_j(\cos\theta)=\cos(j\theta)$ for the Chebyshev polynomial give

$$
 \log x=2\log[(M+h)/2]+
 2\sum_{\substack{j\ge1\\\mathrm{Fourier\ modes}}}
       \frac{(-1)^{j+1}r^j}{j}T_j(t).
$$

Write $p_J(x)$ for the terms of degree at most $J$. Since
$\log P_m=\operatorname{Tr}\log H/4$, where $H$ has $12V$ rows,

$$
 \left|\log P_m-\tfrac14\operatorname{Tr}p_J(H)\right|
 \le \frac{6V r^{J+1}}{(J+1)(1-r)}.
$$

For $0<\delta<1$ choose
$J=\max(4L+4,\lceil(1-r)^{-1}\log[12V/(\delta(1-r))]\rceil)$, omitting the box-size term when the spatial field is specified.
The right side is at most $\delta$, and $2r^J\le\delta/(6V)$.
Use the original Wilson weight times
$\mathbf1_{\rm good}\exp[\operatorname{Tr}p_J(H)/4]$ as a positive gauge density.
The indicator is the product of the original good-box tests on the spatial links. The trace is a sum of rooted closed transport paths of at most $2J$ nearest-neighbor steps, with the full Clifford and color traces. In particular the positive weight factors into local gauge-invariant functions. The good-box tests have diameter at most $8L+4\le 2J$ with the lengths of the preceding theorem.

On a growing lattice this trace can be computed deterministically in $O(VJ\min(N,4J+1)^4)$ arithmetic operations. In each cyclic coordinate color the distance-$2J$ graph greedily with at most $\min(N,4J+1)$ colors. The Cartesian product coloring ensures distinct sites in one class have distance greater than $2J$. For each class and spin-color basis vector apply the degree-$J$ polynomial recurrence to the vector carrying that basis vector at the sites of the class. Reading the same component at each selected site gives its exact diagonal element by finite propagation. This computes every site density with $O(V)$ working storage per probe. It requires no random trace estimation. The bound is per evaluation of a gauge field.

### Complete complementary rows

For the original antisymmetric matrix $CD_m$, replace its inverse on the good set by the polynomial

$$
 \frac{1-R_J(H)}{H}\,(CD_m)^\dagger,\qquad
 R_J(x)=\frac{T_J((M^2+h^2-2x)/(M^2-h^2))}
                  {T_J((M^2+h^2)/(M^2-h^2))}.
$$

Here $(1-R_J(x))/x$ is a polynomial of degree $J-1$ since $R_J(0)=1$. The replacement has range at most $2J-1$. The real polynomial intertwines $(CD_m)^\dagger(CD_m)$ and $(CD_m)(CD_m)^\dagger$ across the adjoint. Transposing therefore negates the replacement, as required for every Wick Pfaffian. The denominator in $R_J$ is $(r^{-J}+r^J)/2$. The inverse error is $R_J(H)(CD_m)^{-1}$ and has norm at most $2r^J/h$.

On $2k$ orthonormal rows the Pfaffian derivative in direction $E$ is bounded by $k\|E\|\|G\|^{k-1}$ at a skew matrix $G$. Indeed the complementary cofactor matrix has norm bounded by $\|G\|^{k-1}$ by paired skew singular values. Its contraction with $E$ has a factor $1/2$ and trace dimension $2k$. Continuity covers singular compressions. Interpolation between the original covariance and its polynomial replacement bounds the error by
$k(2r^J)(1+2r^J)^{k-1}h^{-k}\le\delta e^\delta h^{-k}$, since $k\le6V$. Arbitrary unit rows follow by the Gram determinant, including dependent rows. For $k=0$ the Wick contraction equals one.

### Normalized fine and coarse observables

For the original degree-$2k$ signed contraction use the original signed vacuum normalization. For its approximation use the new positive vacuum normalization and the polynomial Wick contraction. Their difference, integrated against any gauge spectator of modulus at most one, is bounded by

$$
 h^{-k}\left[
 \frac{\varepsilon(1+(1-\varepsilon)^{-1})}{1-2\varepsilon}
 +e^{2\delta}-1+\delta e^\delta\right].
$$

Indeed the bad-set source has absolute integral at most $\varepsilon Z_{F_k}$, and $Z_{F_k}/Z_m\le h^{-k}/[(1-\varepsilon)(1-2\varepsilon)]$. The difference between the original signed vacuum integral and the exact good-set vacuum integral is at most $\varepsilon Z_{\rm abs}$. The resulting change of normalization for the good-set source costs at most $h^{-k}\varepsilon/(1-2\varepsilon)$. The normalized truncated and exact good-set vacuum densities have ratio in $[e^{-2\delta},e^{2\delta}]$ on their common support. This accounts for the change of positive density before the Wick interpolation. These estimates hold conditional on any fixed temporal field, and hold directly for the joint measure after integrating the uniform bad-set inequalities. The test rows may depend measurably on the links if their norm products remain bounded by one.

For $\delta=N^{-p}$ at a fixed strict running margin this gives $J=O((\log N)^2)$; at the shrinking margin it gives $J=O((\log N)^{13/6})$. The smooth polynomial weights and finite-range row replacements can thus be evaluated to the displayed full-source accuracy with $V$ times a power of $\log N$ operations per gauge field. Choosing a larger fixed $p$ controls any fixed original polynomial row rescaling. The quantitative cost $h^{-k}$ remains at every source degree.

Apply the same normalized October gauge kernel in both measures. The conditional mean of any bounded coarse gauge mark at its incoming fine field has the same supremum bound. The preceding inequality applies to this conditional mean, including for a whole sequence of normalized gauge pushes, with no factor from the number of pushes. One may therefore use the positive gauge density and finite-range contractions on the incoming side with the stated additive error for the measured outgoing integral. The construction supplies no small activity norm for the nonlinear joint fermion/gauge blocking and no relative error for a Ward signal of unknown magnitude. [Recovered October marked push](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/october/OctoberMarkedPushIntegral.lean)

The [Lean proof](OctoberSeaError.lean) checks the integrated norm contraction and bounded coarse mark for the submitted `YM.RG.StepData` gauge kernel. The [independent analytic review](../reviews/local_sea.md) also gives the smaller density and Wick error terms $2\tanh(\delta/2)$ and $e^\delta-1$.
