# A local, summable fifth-degree remainder for the native gluino fluctuation

**Scope.** This proves an ultraviolet bound for the gapped fine-gluino factor of the existing four-dimensional construction. It includes the change of the covariant averaging map when the gauge connection changes. It gives an absolutely convergent local expansion, uniformly in the number of cells, for its determinant terms of operator degree at least five. The connection is the same reconstructed adjoint connection, the spinor has the same four spin components, and no additional fields or change of regulator is made.

The source-inclusive factorization, treatment of coarse zero modes, heat-cutoff removal, and separated second gauge-link response are already in [the fermion refinement construction](../../fermion_refinement.md) and [the gauge-response proof](../../gluino_gauge_response.md) on main commit `beade3ad5b5921bc99235783c8bd54bd6c7e8633`. They are inputs, not new claims here. The present contribution is the explicit fifth singular-value estimate, the volume-independent local estimate, and the rooted sum of higher determinant terms. The bounds concern the gapped fine factor. They do not bound the logarithm of the massless coarse Pfaffian at its zeros.

## 1. The existing gap gives a fifth singular-value sum

Use unit gauge cells on a four-torus with integer periods at least one and volume $V$. The operator and covariant average are those of the existing construction:

$$
L=\not D+2B^\dagger B.
$$

The largest norm of any of the six adjoint curvature matrices is at most $10^{-6}$. The [existing gap proof](../../flat_background_block.md), applied also to the adjoint, gives the following explicit common inverse bound. Write

$$
M=\frac{100}{81}
 \left[\frac1{\sqrt2}+\frac{52}{\pi}(1+\sqrt2)\right]^2.
\qquad \|L^{-1}\|\le M.
\tag{1}
$$

Here $M>1$. Squaring the covariant Dirac operator and using the curvature bound gives, for every spinor in its domain,

$$
\|\nabla u\|^2\le\|\not D u\|^2+6\cdot10^{-6}\|u\|^2.
$$

Consequently the positive connection Laplacian $\nabla^*\nabla$ obeys

$$
\big\|(1+\nabla^*\nabla)^{1/2}L^{-1}\big\|
\le E,
\qquad
E=\left[(1+6\cdot10^{-6})M^2+(1+2M)^2\right]^{1/2}.
\tag{2}
$$

The quantity $\|T\|_5=(\operatorname{Tr}|T|^5)^{1/5}$ is the fifth singular-value norm of a compact operator. Its fifth power is the sum of the fifth powers of the singular values. No finite-mode restriction is needed below.

Parallel transport is unitary. The heat kernel of the connection Laplacian is therefore dominated in operator norm by the scalar torus heat kernel. This follows directly from the Brownian-bridge representation: its extra factor is unitary parallel transport, of norm one. The fiber rank is $4\cdot3=12$. For the scalar heat kernel, comparison of a decreasing Gaussian sum with its integral gives

$$
\operatorname{Tr}e^{-t\nabla^*\nabla}
\le12V\left[1+(4\pi t)^{-1/2}\right]^4.
$$

Integrate this inequality against $t^{3/2}e^{-t}/\Gamma(5/2)$, where $\Gamma$ is the Euler gamma function. The five terms of the binomial expansion give exactly

$$
\frac1{\Gamma(5/2)}
\int_0^\infty t^{3/2}e^{-t}
 \left[1+(4\pi t)^{-1/2}\right]^4\,\mathrm dt
=1+\frac{11}{3\pi}+\frac3{4\pi^2}.
\tag{3}
$$

Factor $L^{-1}=(1+\nabla^*\nabla)^{-1/2}
[(1+\nabla^*\nabla)^{1/2}L^{-1}]$ and use the ideal inequality for singular-value norms. Equations (2)–(3) prove

$$
\boxed{
\|L^{-1}\|_5^5
\le12V E^5\left(1+\frac{11}{3\pi}+\frac3{4\pi^2}\right).
}
\tag{4}
$$

This bound is uniform in the admissible background, its flat holonomies, the bundle topology, and the torus periods. The curvature restriction enters the gap and (2); heat domination itself needs only a unitary connection. The already established heat estimate for $L^\dagger L$ supplies an alternative direct Mellin proof of fifth summability, with less explicit constants.

## 2. Actual changes of the covariant average

Identify two nearby reconstructed bundles by the unitary polar isometry used in [the gauge-response proof](../../gluino_gauge_response.md). Pull back the second connection and the site fibers under the same identification. Write $a$ for the resulting difference of connections. The norm $\|a\|_\infty$ below is the supremum, over unit tangent vectors, of the operator norm of their adjoint action on color. This is a norm of a connection difference, so it transforms homogeneously.

Each averaging path is the straight radial segment in the covering cube of side $13/4$, and its length is at most $13/4$. Duhamel's formula for the two unitary transports gives

$$
\|\mathcal P^{A+a}_{i\leftarrow y}
       -\mathcal P^A_{i\leftarrow y}\|
\le\frac{13}{4}\|a\|_\infty.
$$

Jensen's inequality for the nonnegative averaging weights, followed by their partition of unity, therefore gives

$$
\|B(A+a)-B(A)\|\le\frac{13}{4}\|a\|_\infty,
\qquad \|B(A+a)\|,\|B(A)\|\le1.
$$

Clifford multiplication by the connection difference has norm at most $4\|a\|_\infty$. Thus the **full** operator difference, denoted by $\Delta L=L(A+a)-L(A)$, satisfies

$$
\boxed{
\|\Delta L\|
\le\|\not D_{A+a}-\not D_A\|
  +2\|B(A+a)^\dagger B(A+a)-B(A)^\dagger B(A)\|
\le17\|a\|_\infty.
}
\tag{5}
$$

The estimate changes with neither the number of sites nor the auxiliary fermion cutoff. It does not freeze $B$. Connection differences are compared in one bundle chart; this assertion does not connect distinct topological components through a single chart.

There is also an exact local decomposition. With $\rho_i$ the existing partition weights and $B_i$ the row at site $i$, set

$$
\Delta L_i=
\rho_i(\not D_{A+a}-\not D_A)
+2\left[B_i(A+a)^\dagger B_i(A+a)
       -B_i(A)^\dagger B_i(A)\right].
\tag{6}
$$

Then $\Delta L=\sum_i\Delta L_i$. Both arguments of each kernel are in the fixed cube around $i$, and

$$
\|\Delta L_i\|\le17\|a\|_{\infty,Q_i}.
\tag{7}
$$

For multiplication, both-argument support means diagonal support in that cube. The bound for each row follows from the same Jensen estimate and $0\le\rho_i\le1$. Formula (6) supplies the local perturbations used in §5 for the actual varying gauge average.

## 3. A convergent fifth-degree relative log-Pfaffian

Assume $M\|\Delta L\|<1$, and write $T=L^{-1}\Delta L$. Define the higher-degree relative log-Pfaffian by the convergent trace series

$$
\mathcal R_5(T)
=\frac12\sum_{r=5}^\infty
 \frac{(-1)^{r+1}}r\operatorname{Tr}T^r.
\tag{8}
$$

For the positive modulus use its real part. The series is the degree-at-least-five part of the logarithm of the Majorana determinant under an affine change of the operator. For finite antisymmetric matrices this follows exactly from the square of the Pfaffian and the logarithm branch continuous at $\Delta L=0$. In the continuum, (8) itself is defined without a short-distance cutoff.

The singular-value Holder inequality gives

$$
\|T^r\|_1\le\|T\|_5^5\|T\|^{r-5},
\qquad r\ge5.
$$

Therefore

$$
\boxed{
|\mathcal R_5(T)|
\le\frac{\|T\|_5^5}{10(1-\|T\|)}
\le
\frac{12VE^5(1+11/(3\pi)+3/(4\pi^2))\|\Delta L\|^5}
     {10(1-M\|\Delta L\|)}.
}
\tag{9}
$$

There is a quantitative cutoff-stability statement requiring no choice of cutoff scheme. If operators $T,S$ have operator norms at most $q<1$ and fifth singular-value norms at most $b$, telescoping $T^r-S^r$ and placing five factors in the fifth singular-value ideal gives

$$
|\mathcal R_5(T)-\mathcal R_5(S)|
\le\frac{b^4\|T-S\|_5}{2(1-q)}.
\tag{10}
$$

Consequently any regularization converging in that norm has the same remainder limit. The proof is on the original full operator; it does not substitute a finite-dimensional physical theory.

The four omitted operator degrees have not been declared local counterterms. No equality between (8) and the physical heat-subtracted log modulus minus local gauge counterterms is assumed or proved here. On substituting $B(A+a)$, even the higher derivatives in $a$ of the omitted operator degrees need not vanish, since $B$ depends nonlinearly on $a$. Renormalizing those degrees while preserving the gauge and supersymmetry identities remains a separate task. Thus (9) is not a claim that all higher gauge-field vertices have already been renormalized by removing a fourth-order polynomial in $a$.

## 4. A local fifth singular-value estimate and exponential decay

Let $\chi$ be a scalar cutoff with $0\le\chi\le1$ whose support has volume at most $s$ in unit-cell coordinates. Heat domination yields

$$
\|\chi e^{-t\nabla^*\nabla}\|_{\mathrm{HS}}^2
\le12s\left[1+(8\pi t)^{-1/2}\right]^4,
\qquad
\|\chi e^{-t\nabla^*\nabla}\|\le1.
$$

The Hilbert–Schmidt norm is the square root of the sum of squared singular values. Combining these two inequalities gives a fifth singular-value norm bounded by the fifth root of the first right hand side. Integrate the formula for $(1+\nabla^*\nabla)^{-1/2}$. The inequality $(1+x)^{4/5}\le1+x^{4/5}$ gives

$$
\|\chi(1+\nabla^*\nabla)^{-1/2}\|_5
\le(12s)^{1/5}
 \left[1+(8\pi)^{-2/5}\frac{\Gamma(1/10)}{\sqrt\pi}\right].
\tag{11}
$$

The small-time integral converges because its strongest singularity is $t^{-9/10}$. Multiplying by (2) makes (11) a local bound for $\chi L^{-1}$, with no factor of the torus volume.

For exponential decay choose $\lambda=1/(40M)$. Conjugation by the exponential of $\lambda$ times a real one-Lipschitz function changes $L$ by at most

$$
\lambda+2(e^{13\lambda/2}-1).
$$

The differential term uses Clifford multiplication by its gradient. The integral kernel of $B^\dagger B$ has range at most $13/2$, with absolute row and column integrals at most one, giving the second term. Since $M\ge1$ and $e^x-1\le x/(1-x)$ for $0\le x<1$,

$$
M[\lambda+2(e^{13\lambda/2}-1)]
\le\frac1{40}+\frac{26}{67}=\frac{1107}{2680}<\frac12.
$$

The conjugated inverse has norm at most $2M$. Its bound corresponding to (2) is at most $2E$: the perturbed zero-order term has norm at most $2+1/(2M)$. Apply (11) to this inverse and choose the Lipschitz function to be distance from the second support. If $d$ is the distance between the supports of $\chi_i,\chi_j$, each of volume at most $s$, then

$$
\begin{aligned}
\|\chi_i L^{-1}\chi_j\|&\le2M e^{-\lambda d},\\
\|\chi_i L^{-1}\chi_j\|_5
&\le2E(12s)^{1/5}
 \left[1+(8\pi)^{-2/5}\frac{\Gamma(1/10)}{\sqrt\pi}\right]e^{-\lambda d}.
\end{aligned}
\tag{12}
$$

These are estimates on the full covariant spinor operator. They use no spinor component calculation.

For perturbations $V_i=\chi_iV_i\chi_i$, the cyclic trace of $r\ge5$ inverse-perturbation factors is now bounded by taking five inverse factors in the fifth singular-value norm and the remaining factors in operator norm. With support centers $i$ and fixed support radius, there is an explicit volume-independent constant $K$, obtained by taking the larger of the two prefactors in (12) and multiplying by $e^{2\lambda\text{radius}}$, such that

$$
\left|\operatorname{Tr}(L^{-1}V_{i_1}\cdots L^{-1}V_{i_r})\right|
\le K^r\prod_{j=1}^r\|V_{i_j}\|
 \exp\left[-\lambda\sum_{j=1}^r d(i_j,i_{j+1})\right],
\quad i_{r+1}=i_1.
\tag{13}
$$

The connected mixed derivative of (8) for an affine perturbation by $r$ sources, evaluated at zero source parameters, is exactly $(-1)^{r-1}/2$ times the sum of (13) over the $(r-1)!$ cyclic orderings. This bound allows overlapping supports and coincident centers.

For actual variations of original links, this same formula, with the real part, gives the mixed derivative of the renormalized gapped modulus when the link neighborhoods are pairwise sufficiently separated. In that case all mixed derivatives of $L$ vanish, the local heat subtractions have no mixed derivative, and repeated differentiation of the [existing second-response formula](../../gluino_gauge_response.md) gives the cyclic formula. For nearby nonlinear link variations additional mixed derivatives of $L$ occur; (13) alone does not remove them.

## 5. An absolutely summable local expansion

Let $\Delta L=\sum_iV_i$, with both-argument support in the fixed neighborhoods above and $\|V_i\|\le h$. The actual decomposition (6) is one instance. Retain $M\|\Delta L\|<1$, and assume also $KDh<1$, where

$$
D=\sup_i\sum_j e^{-\lambda d(i,j)/2}
\le\left(\frac{1+e^{-\lambda/4}}{1-e^{-\lambda/4}}\right)^4.
\tag{14}
$$

The sum is over lattice sites with the periodic Euclidean metric. To verify (14), choose shortest integer representatives and use the four-dimensional inequality between the Euclidean norm and one half of the sum of the absolute coordinates, then sum four geometric series. The bound is independent of the periods.

Group the ordered tuples in (8) by their finite set of visited sites. Call the resulting coefficient for a set $I$ its perturbation loop activity $w(I)$; thus the definition contains the exact factor $(-1)^{r+1}/(2r)$ and sums all lengths $r\ge5$, including repeated visits. The set records where the perturbations are supported. The activity still depends on the entire base connection through $L^{-1}$; it is not a gauge functional with strict support in $I$. Let $\tau(I)$ be the smallest total length of a tree connecting the sites of $I$, and set it to zero for a singleton. A cycle visiting $I$ has length at least $\tau(I)$. For every fixed site $i$,

$$
\boxed{
\sum_{I\ni i}e^{\lambda\tau(I)/2}|w(I)|
\le\frac{K^5D^4h^5}{2(1-KDh)}.
}
\tag{15}
$$

Indeed a length-$r$ tuple containing $i$ has at most $r$ possible root positions, canceling the denominator $r$. Half the decay in (13) pays for the tree weight. Discard the remaining closing-edge decay and sum the other $r-1$ edges by (14). This gives $(Kh)^rD^{r-1}/2$; summing from $r=5$ proves (15). Absolute convergence justifies the grouping. The proof does not invoke a statistical-mechanical cluster expansion, and it makes no assertion about the lower-degree or coarse-zero-mode factors.

## 6. Physical scale and a summable scale tail

At physical block length $\ell$, use physical volume measure for fine spinors and the site inner product $\ell^4\sum_i\langle\cdot,\cdot\rangle_i$. Let $B_\ell$ be the unitary rescaling of the unit-cell average, equivalently the same normalized physical cell average with this weighted site inner product. Its adjoint is taken in these inner products. The native fine operator is

$$
L_\ell=\not D+\frac2\ell B_\ell^\dagger B_\ell.
$$

Its inverse has norm at most $M\ell$, and (4) becomes

$$
\|L_\ell^{-1}\|_5^5
\le12\operatorname{Vol}\,\ell E^5
       \left(1+\frac{11}{3\pi}+\frac3{4\pi^2}\right),
\tag{16}
$$

where $\operatorname{Vol}$ is physical four-volume. This follows by unitary coordinate rescaling: each inverse contributes $\ell$, and the number of unit cells is $\operatorname{Vol}/\ell^4$. The curvature hypothesis is $\ell^2\|F\|_\infty\le10^{-6}$. The actual varying-average bound (5) is unchanged in physical units, because path length acquires $\ell$ while the stabilizer coefficient acquires $1/\ell$.

For a common bound $v$ on the physical norms of the operator perturbations, equations (9) and (16) give

$$
|\mathcal R_{5,\ell}|
\le
\frac{12\operatorname{Vol}\,\ell E^5
 (1+11/(3\pi)+3/(4\pi^2))v^5}
 {10(1-M\ell v)}.
\tag{17}
$$

For the three-adic sequence $\ell_j=\ell_J3^{-(j-J)}$ with $M\ell_Jv<1$, the total high-degree bound is consequently

$$
\boxed{
\sum_{j=J}^\infty|\mathcal R_{5,\ell_j}|
\le
\frac{36\operatorname{Vol}\,\ell_J E^5
 (1+11/(3\pi)+3/(4\pi^2))v^5}
 {20(1-M\ell_Jv)}.
}
\tag{18}
$$

For fixed bounded physical perturbations this tail tends to zero as $\ell_J$ tends to zero. The factor $\ell$ is the exact four-dimensional power count $\ell^5\ell^{-4}$. Each term is the remainder of its own native gapped block. The bound does not identify these terms as the complete changes of effective action between successive physical gauge spacings.

## 7. What has and has not been proved

Equations (9), (15), and (18) establish a nonperturbative, absolutely convergent higher-degree determinant remainder for sufficiently small bounded changes of the **actual** native fine operator. They hold uniformly in auxiliary ultraviolet resolution. Equation (15) is also uniform in gauge-lattice volume and controls a local sum, rather than only a total determinant.

These estimates do not complete the four-dimensional supersymmetric Yang–Mills construction. The gauge path integral is not restricted to connection differences bounded in physical units as the scale vanishes. The first four operator degrees still need local, gauge-covariant treatment; their nonlinear averaging contributions cannot be discarded. The massless coarse Pfaffian and its zero-mode-saturated source coefficients remain in the joint integral. Finally one needs a comparison across successive physical gauge spacings with uniform renormalized correlation bounds and the four supersymmetry Ward identities. None of those conclusions is inferred from a small fifth-degree remainder.

`fermion_fifth_remainder.py` checks the heat constant, the exponential-conjugation constant, the scale-sum factor, fifth and sixth connected Majorana derivatives, and a nonlinear varying-average example by exact rational and symbolic arithmetic. In the last example, omitting the averaging-map variation changes the fifth coefficient, demonstrating why (5)–(7) are necessary.
