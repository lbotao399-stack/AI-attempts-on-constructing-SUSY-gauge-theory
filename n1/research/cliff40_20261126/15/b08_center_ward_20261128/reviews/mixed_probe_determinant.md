# A uniform determinant floor for the whole electric–magnetic probe interval

For the original Ward matrix with probe $(1-u)\chi^E+u\chi^B$, let $\delta_{N,0}(u)$ denote its fixed-period compact reference determinant. For every $3\mid N$, $N\ge9$, every $|m|\le1/2592$ and every $u\in[0,1]$,
$$
 \boxed{\delta_{N,0}(u)\ \ge\ \frac38\,
 \frac{18\sinh^3\omega_b\cosh\omega_f\sinh(N\omega_b/3)}
 {N^6b^2\sinh^2(N\omega_b/2)\cosh^2(N\omega_f/2)}>0.}                 \tag{1}
$$
The right side uses the original axial momentum $(2\pi/N,0,0)$ and its two energies in [the full-probe determinant, (24)–(26)](../../b08_physical/determinant/all_period_reference_determinant.md). In particular the same factor $3/8$ multiplies the explicit uniform lower bound on $N^9\delta_{N,0}$ in (28)–(30) of that source. At each fixed period the original signed Haar determinant divided by $g^4$ is consequently positive across the entire mass and probe rectangle for all sufficiently small positive $g$.

**The mixed term.** In the [split table](split_probe_roots.md) use the weights $p$, strengths $E,B$, scalar and energy ratios $a,r$, image functions $x,y,z$ and centered difference $D$ of the original determinant source. The electric, magnetic and mixed terms of the determinant have weights $(1-u)^2,u^2,u(1-u)$ respectively. The mixed term is
$$
 \left[\sum pBa z\right]\left[\sum pEa Dz\right]
 +\left[\sum pB(x+ry)\right]\left[\sum pE Dx\right]
 +\left[\sum p(Ex+Bry)\right]\left[\sum pBr Dy\right].                \tag{2}
$$
All sums contain the compact harmonic mode. In (2) assign momentum label $i$ to the magnetic and $j$ to the electric factor. After removing the nonnegative terms containing $y_i$ or $y_j$, it suffices to show
$$
 x_i Dx_j+r_i x_j Dy_i+a_i a_j z_i Dz_j\ge0.                              \tag{3}
$$
The case $a_i a_j\ge0$ follows from the nonnegative images. Opposite signs require $m<0$. Put $M_i=b_i-\cosh\omega_{f,i}$ and $F_0=|\log(1+m)|$. At zero momentum $M_0=-\sinh F_0$. For any momentum $i$, with $d_k=1-\cos k_k$ in the three spatial directions and $b_0=1+m$, the Wilson identities give
$$
 2b_i b_0(M_i-M_0)=b_0\left(w_i^2+\sum_k d_k^2\right)+m^2w_i\ge0,
 \qquad \omega_{f,i}\ge F_0 .
$$
For the energy inequality subtract $\cosh F_0$ from the dispersion: the resulting numerator with denominator $2b_i b_0$ is $(2b_0^2-m^2)w_i+b_0(w_i^2-\sum_kd_k^2)\ge0$.

If $a_i<0$, then $|M_i|\le\sinh F_0$. Write $h=N/2-t=N/6$. The function $\tanh(hv)/\sinh v$ decreases for $v>0$, since its logarithmic derivative is $2h/\sinh(2hv)-\coth v\le1/v-\coth v<0$. Thus
$$
 |a_i|z_i/x_i\le\tanh(h F_0)\le\tanh(h\omega_{f,j}),\qquad
 Dx_j\ge\tanh(h\omega_{f,j})Dz_j .
$$
The second inequality follows termwise from the centered addition formulas (15). Using $|a_j|\le1$ proves (3), including the magnetic zero mode.

If $a_i>0$ and $a_j<0$, compare $Dx_j/x_j$ with $Dz_j/x_j$ using (15). The term in $Dx_j/x_j$ containing $\sinh\omega_{b,j}\cosh\omega_{f,j}\tanh(h\omega_{b,j})$ dominates the corresponding negative term because all three extra factors $|a_i\,a_j|$, $z_i/x_i$ and $\tanh(h\omega_{f,j})$ are at most one. The remaining possible loss, after division by $x_i x_j$, is bounded by
$$
 |a_i|\tanh(h\omega_{f,i})\cosh\omega_{b,j}|M_j|.
$$
On the other hand,
$$
 \frac{r_i Dy_i}{x_i}\ge
 \frac{\sinh^2\omega_{b,i}\cosh\omega_{f,i}}{\sinh\omega_{f,i}}
                      \tanh(h\omega_{f,i}).
$$
Here $M_i\le w_i^2/b_i<2w_i^2$ by the signed Wilson formula, $|M_j|\le\sinh F_0<1/2000$, and $\cosh\omega_{b,j}\le7$. Therefore $M_i|M_j|\cosh\omega_{b,j}< w_i^2\le\sinh^2\omega_{b,i}\cosh\omega_{f,i}$. This covers the electric zero mode as well. Hence (3) and the full mixed coefficient (2) are nonnegative.

**Axial floors.** The [pure-probe determinant argument](probe_root_dependence.md) gives the full axial bound (26) for the electric determinant. For the magnetic determinant the axial term is at least $p^2B^2 r x Dy$. By (15),
$$
 r x Dy\ge\sinh\omega_b\cosh\omega_b\cosh(h\omega_b)
              \sinh(h\omega_b)\cosh^2(h\omega_f).
$$
Relative to the electric diagonal term $p^2 E^2(x Dx-z Dz)$ of (21), this is, after multiplication by $p^2B^2$, at least $(B/E)^2\cosh\omega_b/\cosh\omega_f$ times that electric diagonal term. On the selected axis $w\le2\pi^2/81<1/4$ and $B/E=(2-w)/(2+w)>7/9$. At any momentum $\cosh\omega_f-\cosh\omega_b=(m^2-w^2-\sum_kd_k^2)/(2b)$, so $\cosh\omega_f<(1001/1000)\cosh\omega_b$. The magnetic axial bound therefore exceeds $3/5$ of (26). With (2) nonnegative, the coefficient in (1) follows from
$$
 (1-u)^2+\tfrac35u^2=\tfrac38+\tfrac85(u-\tfrac58)^2 .
$$

At each fixed period the [compact signed residue, §1](../../b08_physical/determinant/sources/compact_ward_root.md) gives uniform convergence of the six normalized rows on the mass cap for each pure probe. Their affine dependence on $u$ gives uniform convergence on the rectangle, and (1) has a positive minimum there. Combined with the [all-period endpoint signs](all_period_negative_endpoint.md) and the [mixed numerator polynomial](global_probe_uniqueness.md), every convex probe consequently has a well-defined Ward quotient across the cap and at least one zero at each $N\ge42$ for all sufficiently small positive $g$ at that $N$. A coupling threshold uniform in $N$ remains open.

The [exact checker](check_mixed_probe_determinant.py) expands both dispersion identities and the determinant polynomial, and verifies the rational constants and the last square completion.
