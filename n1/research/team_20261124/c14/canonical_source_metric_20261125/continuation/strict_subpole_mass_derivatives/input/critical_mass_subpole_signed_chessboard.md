# Signed Wilson normalization and the first singular pair below the one-loop coefficient

For the original thermal Wilson–Majorana torus write $V=N^4$, $\beta=4\log N/K$ with $K>0$, and use the [coefficient $b_{\rm pole}=-\beta m_{\rm pole}^{(1)}$](critical_mass_dirac_maxwell_edge.md). Choose a fixed $0<b<b_{\rm pole}$. Assume the torus tiles by $L^4$-site cubes with $\sqrt\beta\le L\le2\sqrt\beta$ and $N/L$ even. This includes a cofinal sequence $N=3\cdot2^j$ by choosing the smallest power of two at least $\sqrt\beta$. There exist $c,C>0$ such that, uniformly for $-b/\beta\le m\le0$ and all sixteen spin seams $s$, the original oriented partition $Z_{m,s}$ is positive for large $N$. Write $F_k(m,s)$ for the undivided complementary comass at degree $2k$, with $F_0=|\operatorname{Pf}(CD_{m,s})|$. With the unnormalized Wilson gauge integral $\int e^{-\beta E}\,dU$, one has
$$
 1\le \frac{\int e^{-\beta E}\max_{0\le k\le6V}
                   (c/\beta)^k F_k(m,s)\,dU}{Z_{m,s}}
              \le 1+C e^{-c\beta^2}.
 \tag{1}
$$
There is a common gauge event outside of which the original matrices at **every** mass in the interval and every seam have positive orientation and least singular value at least $c/\beta$. The numerator in (1) integrated on this exceptional event alone is at most $C e^{-c\beta^2} Z_{m,s}$. Thus the estimate applies to arbitrary bounded gauge spectators and to original source coefficients even at Majorana kernels. The constants depend on the strict margin below $b_{\rm pole}$.

**Local positive comparison.** Choose $b<b_1$ strictly below the constrained Maxwell coefficient at a sufficiently large fixed $\lambda$. Mark a tiling box if its internal $W+\lambda D_0^*D_0$ form has lowest eigenvalue at most $b_1/\beta$. Here $W=\operatorname{Re}D_0$ is the Wilson half-Laplacian and the Dirac squares keep only interior rows. The mark uses only internal gauge links, is invariant under coordinate reflections, and is the same at all spin seams. Write $P$ for multiplication by the indicator of all marked sites, $A=c_1P/\beta$ with $c_1/4>b_1$, $R=I+\lambda D_{m,s}$, $D'=D_{m,s}R^{-1}$ and $H=(I+\lambda A)^{-1}A$. For $t=c_0/\beta$ with sufficiently small fixed $c_0>0$ the contact inequality is
$$
                          \operatorname{Re}D'+A/2\ge tI .
 \tag{2}
$$
Indeed $R^*(\operatorname{Re}D')R=W+mI+\lambda D_{m,s}^*D_{m,s}$ and $\|PRu\|^2\ge\|Pu\|^2/2-\lambda^2\|D_{m,s}u\|^2$. After expanding $D_{m,s}^*D_{m,s}=D_{0,s}^*D_{0,s}+2mW+m^2 I$, the resulting form is bounded below by $(1-C/\beta)(W+\lambda D_{0,s}^*D_{0,s})+mI+c_1 P/(4\beta)$. The first form dominates $(1-C/\beta)b_1(I-P)/\beta$ by omission of crossing bonds and boundary rows. Boundedness of $R$ proves (2). Its inverse is bounded too, by $\operatorname{Re}R\ge(1-\lambda b/\beta)I$.

The [contact contraction for every original source](critical_mass_contact_accretivity.md) and the [exact Pfaffian factorization](critical_mass_spatial_dirac_signed_cost.md) give, fieldwise,
$$
 \max_k(t^{-1}+\lambda)^{-k} F_k(m,s)\le
   \det(I+\lambda A)^{1/2}\operatorname{Pf}(C(D_{m,s}+H)).
 \tag{3}
$$
The right side is positive. Indeed $(D'+A)R=(I+\lambda A)(D_{m,s}+H)$, and (2) ensures invertibility at all masses up to zero with fixed $A$. Continuing to a positive mass fixes the orientation. Singular original fields are included by continuity of the complementary tensors with the chosen $A$ held fixed. On the event of no mark, $A=H=0$ and the right side is the original positive vacuum. There (2) also gives $\|D_{m,s}^{-1}\|\le t^{-1}+\lambda$ using $D_{m,s}^{-1}=(D')^{-1}-\lambda I$.

**Integrating the lifted weight.** Initially take all four fermion directions antiperiodic and normalize the signed integral by its original vacuum $Z_{m,{\rm A}}$. In each of the $M=V/L^4$ boxes let $Y_0$ be its mark indicator. Let $Y_1$ be this same indicator multiplied by the Berezin exponential adding the constant bare mass $h=(c_1/\beta)/(1+\lambda c_1/\beta)$ at every site in that box and by $(1+\lambda c_1/\beta)^{6L^4}$. Each site has twelve spin-color rows. The product of the factors $1+Y_1-Y_0$ inserts exactly the right side of (3) into the original gauge integral in place of its original Pfaffian. This is a polynomial identity before gauge integration and requires no division by a fieldwise Pfaffian.

Disseminating either one of the two marked types to the whole torus requires every tiling box to be marked. Its pure probability is at most $e^{-cV}$ by the [constrained mesoscopic rank and fixed-box pressure](critical_mass_quenched_chessboard_review.md). In the first type the mass stays $m$; in the second it becomes $m+h$ everywhere and the scalar costs at most $e^{CV/\beta}$. The [extensive marked numerator estimate](critical_mass_disseminated_lift_cost.md) bounds both fully disseminated integrals by $Z_{m,{\rm A}}e^{-c'V}$. The [four-axis reflection inequality](critical_mass_all_ap_reflection.md) therefore gives
$$
 \left|\left\langle\prod_{B\in S\;\mathrm{marked\ insertions}}
                          Y_{i_B}(B)\right\rangle_{\rm A}\right|
          \le q^{|S|},\qquad q=e^{-c'L^4},\qquad i_B\in\{0,1\},
 \tag{4}
$$
for every set $S$ of different boxes. Each unused box contributes the identity to its own fully disseminated normalized integral. Reflection is applied before integrating out the Grassmann variables.

Expanding the product over boxes gives the following bounds for the positive lifted partition $Z_{\rm lift,A}$ and for its integral with one specified mark $B$ enforced:
$$
 \left|Z_{\rm lift,A}/Z_{m,{\rm A}}-1\right|
      \le(1+2q)^M-1,\qquad
 \frac{Z_{\rm lift,A}(B\ \mathrm{marked})}{Z_{m,{\rm A}}}
      \le q(1+2q)^{M-1}.
 \tag{5}
$$
For the latter, multiplication of the local factor by its own mark indicator gives exactly $Y_1$. The other factors have the same expansion as before. The union bound now applies to the pointwise **positive lifted** weight. Since $M\le N^4=\exp(K\beta)$ and $L^4\ge\beta^2$, both the relative error and the mass of the union of marks are bounded by $C e^{-c\beta^2}$ after reducing $c$. Equation (3) used with $k=0$ controls both original signs on this exceptional set.

**Restoring the physical seam.** The common lifted mass $H$ is site diagonal and all-field gapped. The [closed-path determinant comparison](critical_mass_gapped_comparison_seams.md) bounds the absolute difference of the logs of the positive lifted densities at any two real seams by $C N^3\beta e^{-c N/\beta}$ at every field. The determinant prefactor in (3) is common. Therefore (5) gives the same small exceptional fraction under every lifted seam. On its complement the original and lifted densities agree, and everywhere the modulus of the original vacuum is at most the lifted density. Consequently
$$
 0\le Z_{\rm lift,s}-Z_{m,s}\le 2 Z_{\rm lift,s}(\mathrm{any\ mark}),
 \qquad
 Z_{\rm lift,s}/Z_{m,s}\le 1+C e^{-c\beta^2}.
$$
This proves (1) with a constant $c$ also small enough to have $c/\beta\le(t^{-1}+\lambda)^{-1}$. The same comparison gives $|Z_{m,s}/Z_{m,s'}-1|\le C e^{-c\beta^2}$ for any two seams. The strictly subcritical estimate leaves the first-pair and physical Ward estimates at a propagating critical mass open.
