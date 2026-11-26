# The Lifshitz exponent of the massless singular values

Under the [finite-stiffness hypotheses of the Hermitian density theorem](massless_hermitian_lifshitz_exponent.md), let $\mu$ be a subsequential weak limit of the expected normalized **singular-value** counts of the original $L_2$. For all sufficiently small $u>0$,
$$
c u^{-2}\log(1/u)\le-\log\mu([0,u])\le C u^{-2}\log(1/u).
$$
In particular its double-logarithmic exponent in the original singular-value units is two. The upper count follows from the Hermitian compression in the preceding theorem, since $\|L_2 y\|\,\|y\|\ge\langle y,\operatorname{Re}L_2\,y\rangle$. For the lower count we construct a fine Dirac trial section whose **norm** residual, before the Schur elimination, is of order $R^{-2}$ on a box of side $R$ nine-cells.

**A fine Wilson trial field.** Use the centered local coordinates $t$ of an embedded fine box, with spacing $h=1/R$, away from the thermal seam. The ball $|t|\le1$ fits inside a box of side $R$ nine-cells with a fixed halo for all sufficiently large $R$. Set $g(t)=1-|t|^2$ and $\phi(t)=\max(g(t),0)^6$. On $g>0$ take the real Abelian connection
$$
A_0=-\partial_1\log\phi,\quad A_1=\partial_0\log\phi,\qquad
A_2=-\partial_3\log\phi,\quad A_3=\partial_2\log\phi .
$$
Work on one fixed charged complex adjoint-color line of the diagonal $SU(2)$ subgroup. Any scalar unit phase on this line is realized by a fundamental diagonal $SU(2)$ link. Take a unit spinor $\xi$ in the joint $-1$ eigenspace of $i\gamma_0\gamma_1$ and $i\gamma_2\gamma_3$. The product of the two commuting orthogonal spectral projections has trace one by the Euclidean Clifford traces. Hence $\gamma_1\xi=i\gamma_0\xi$ and $\gamma_3\xi=i\gamma_2\xi$. With $\nabla_\mu=\partial_\mu+iA_\mu$,
$$
(\nabla_0+i\nabla_1)\phi=(\nabla_2+i\nabla_3)\phi=0,
\qquad
\sum_{\substack{0\le\mu\le3\\\mathrm{coordinate\ directions}}}
\gamma_\mu\xi\,\nabla_\mu\phi=0 .
$$
Take the fine field $x(t)=\phi(t)\xi$ in this charged line and zero outside its support. Set a positive link's phase on the charged line to $\exp(i\int A_\mu\,dt_\mu)$ whenever its whole segment lies in $g>\sqrt h$, and to identity otherwise. Only these bounded unitary link values enter the Wilson matrix. On $0<g\le1$, $|A_\mu|\le C/g$, $|\partial_\mu A_\mu|\le C/g^2$, $|\partial_\mu\phi|\le Cg^5$ and $|\partial_\mu^2\phi|\le Cg^4$. It follows that $|\nabla_\mu^2\phi|\le Cg^4\le C$.

At fine sites with $g>2\sqrt h$, both segments of any coordinate direction lie in the prescribed connection region for small $h$. Apply the one-dimensional Taylor formula with integral remainder to the endpoint value transported back to this site. Its first derivative is the transported covariant derivative and its second derivative is the transported $\nabla_\mu^2\phi$. The positive and negative shifts of $x$ are consequently $x\pm h\xi\,\nabla_\mu\phi$ with norm remainders at most $Ch^2$. In the [original Wilson stencil, equation (2)](../../../stage30_20261124/wilson/ward/current_and_ward.md) the zeroth-order terms cancel, and the displayed Dirac equation cancels the first-order term. At sites with $g\le 2\sqrt h$ each neighboring amplitude vanishes or is at most $C h^3$, since $g$ is Lipschitz on the ball enlarged by one unit. Unitarity alone suffices there. The number of nonzero stencil rows is at most $C R^4$, and the region $g\ge1/2$ has at least $cR^4$ fine sites. Thus
$$
\|D_W(0)x\|\le CR^2 h^2,\qquad cR^2\le\|x\|\le CR^2 .
$$

The leading fine residual gives a check of its sign and scale. In the interior, Taylor expansion through second order gives the Wilson term $-h^2\Delta_A\phi/2$ with $\Delta_A=\sum_{\mu\;\mathrm{directions}}\nabla_\mu^2$. The covariant Dirac difference has vanishing first-order term. Third covariant derivatives are bounded by $Cg^3$ on the positive ball, so the divided remainder is bounded by $Ch$. In the removed collar the divided stencil is also $O(h)$ and $|\Delta_A\phi|\le Cg^4$. Since $A$ is a fixed antisymmetric rotation of $\nabla\log\phi$ in the two coordinate planes, its divergence and its contraction with $\nabla\phi$ vanish. Inside the ball,
$$
-\tfrac12\Delta_A\phi=-\tfrac12\phi\,\Delta\log\phi=12(2-|t|^2)(1-|t|^2)^4.
$$
Riemann summation and the radial coordinate $s=|t|^2$ give the exact limit
$$
\lim_{R\to\infty}R^4\,\frac{\|D_W(0)x\|^2}{\|x\|^2}
=144\frac{\int_0^1s(2-s)^2(1-s)^8\,ds}{\int_0^1s(1-s)^{12}\,ds}
=\frac{53144}{55}.
$$

**Exact cancellation by the second block.** Set the intermediate field $y=Q_1x/\sqrt3$ on the prescribed fine links. It is a complex scalar at each site times the same spinor and charged color. Consider a nine-cell throughout which $g\ge3\sqrt h$ on its fine sites. All internal first-block paths have bounded length and lie in the prescribed connection region. Their phases differ from identity by at most $C h/\sqrt h$, and the ratio between the largest and smallest positive $\phi$ on the entire nine-cell is bounded by $\exp(C h/\sqrt h)$ using $|\partial\log\phi|\le C/\sqrt h$ there (enlarging the constant on segments between sites). Each of the 81 intermediate scalar amplitudes is a fixed positive normalization times a sum of such transported fine amplitudes with the original positive path weights. Therefore, for all sufficiently small $h$, the ratio of the largest to the smallest of their moduli is at most two. The central region $g\ge1/2$ also yields $\|y\|\ge cR^2$, and contraction of $Q_1$ gives the matching upper bound.

The 81 moduli in each such cell are side lengths of a closed planar polygon: the largest is less than the sum of the other 80. For completeness, the possible resultant lengths of freely rotated segments fill the interval from $\max(0,2\max_j a_j-\sum_j a_j)$ to $\sum_j a_j$ for lengths $a_j$; adding one segment gives this formula by the two-segment triangle inequalities and continuity. Choose phases of the noncentral sites so that their transported scalar values and the center value have zero sum. A common rotation of all sides fixes the central phase. Prescribe intermediate links inside the cell as a pure gauge in the diagonal subgroup with exactly these site-to-center phases. Then every shortest path to the center has the specified phase, so $(Q_2 y)_{\rm cell}=0$. Centered $3^4$ intermediate cells have disjoint internal links, allowing these prescriptions simultaneously.

If a nine-cell touching the trial has some fine site with $g<3\sqrt h$, all its fine amplitudes are at most $Ch^3$, since its diameter in $t$ coordinates is $O(h)$. On these cells choose arbitrary unitary intermediate links. Contraction of both blocks, their cell-local supports and the bound $C R^4$ on the number of relevant sites give
$$
\|Q_2^\dagger Q_2y\|\le \|Q_2 y\|\le CR^2h^3 .
$$
Cells far from the ball have zero trial on both levels.

**The two Schur rows.** For this prescribed pair,
$$
L_1x-\sqrt3 Q_1^\dagger y=D_W(0)x,\qquad
-\sqrt3 Q_1x+(3I+Q_2^\dagger Q_2)y=Q_2^\dagger Q_2y .
$$
Normalize both fields by the original $\|y\|$. If the actual fine and intermediate links throughout the halo are within adjoint distance $h^2$ of their prescribed ones, the two rows change in norm by at most $C h^2$, by the uniform finite path lengths, row counts and bounded normalized fine norm. The trial fields are kept at their prescribed values. For trials in separated successful halos the two residual vectors have disjoint supports from halo to halo. The two residual estimates therefore hold for every linear combination of these pairs with an extra factor $\|y\|$. The exact identity
$$
L_2y=r_2+\sqrt3 Q_1 L_1^{-1}r_1
$$
for these two sampled residuals, with $\|L_1^{-1}\|\le54$, gives $\|L_2y\|\le C R^{-2}\|y\|$ on the entire trial span. The singular-value min–max principle supplies one small singular value per successful halo.

The original conditional cap insertion bound at link tolerance $h^2$ costs at most $C R^4(1+\beta+z_1+z_2+2\log R)$ in the negative logarithm. Its interpolation constants are uniform in the centers of the target caps, allowing the fine and intermediate patterns above to depend on $R$. Packing separated halos and taking the thermodynamic weak limit gives the claimed lower count, exactly as in the [Hermitian density proof](massless_hermitian_lifshitz_exponent.md).

[Independent AI scope review](massless_lifshitz_scope_review.md)
