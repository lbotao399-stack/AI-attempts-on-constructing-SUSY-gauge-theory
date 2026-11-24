# Pointwise domination of every signed-mass source tensor

Use the ordinary thermal Wilson–Majorana theory, $|m|\le1/2592$ on the signed physical mass side, fine volume $V$ and charge normalization $P_m=\operatorname{Pf}(CD_W(m))/\operatorname{Pf}C$. Write $F_k(m,U)$ for the supremum of the absolute ordered $2k$-source coefficient over unit fine spin-color rows at fixed gauge links, including $F_0=|P_m|$. Put $n=6V$, so the fine spinor dimension is $2n$. If $0\le\delta\le1/2592$ and $h\ge\delta$, then for **all** configurations and $0\le k\le n$,
$$
 F_k(-\delta,U)\le F_k(h,U).
                                                                  \tag{1}
$$

Indeed with $D=D_W(0)$ and $H_0=(D+D^\dagger)/2\ge0$ the exact positive-form difference is
$$
 (D+h)^\dagger(D+h)-(D-\delta)^\dagger(D-\delta)
 =(h+\delta)[2H_0+(h-\delta)I]\ge0 .
$$
Min–max orders every singular value at the two masses. The unitary charge matrix preserves these singular values. A complex skew matrix has a unitary congruence to two-by-two skew blocks with nonnegative amplitudes $s_1\ge\cdots\ge s_n$; the full singular-value list repeats each amplitude twice, including zeros. In the fixed normalized Majorana orientation,
$$
 F_k(m,U)=\prod_{i=1}^{n-k}s_i(CD_W(m)).
$$
To check this formula, orthonormalize the inserted rows: the absolute alternating coefficient acquires the volume of their exterior product, at most one for unit rows. Complete orthonormal inserted directions to a unitary basis. Berezin integration selects the Pfaffian of the compression of the skew form to the complementary $2n-2k$ directions, up to a unit-determinant phase. The square of its modulus is the absolute determinant of that compression. The operator norm of the $(2n-2k)$-th exterior power of the full skew matrix bounds that determinant by $\prod_{i=1}^{n-k}s_i^2$. Choosing the complementary pairs in the unitary skew basis attains equality. This proof also covers exactly singular strata and the fully saturated empty-product coefficient. It proves (1) by multiplying the ordered bounds.

For $h>0$, accretivity gives $s_n(CD_W(h))\ge h$ and the physical orientation gives $P_h\ge0$. On integrating (1) one obtains both a comparison to the full positive-mass source norm and a numerical bound,
$$
 \frac{\int e^{-\beta E}F_k(-\delta,U)\,dH}{Z_{-\delta}}
 \le\left(\frac{1+h}{1-\delta}\right)^{n}
      \frac{\int e^{-\beta E}F_k(h,U)\,dH}{Z_h}
 \le \left(\frac{1+h}{1-\delta}\right)^{n}h^{-k}.              \tag{2}
$$
For the transfer factor, after the [canonical coherent transformation, (1)–(6)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/ba08d49c2c271126511cdea26f640480ad56430b/n1/research/stage35_followup_20261124/sources/signed_mass_transfer_boundary.md), the mass changes only products of unoccupied eigenvalues $b_i+m$ with $1\le b_i\le7$. Thus the positive local Fock operators satisfy $F_h^{\rm can}\le(1+h)^{6V_s}F_0^{\rm can}$ for all $h\ge0$, and $F_{-\delta}^{\rm can}\ge(1-\delta)^{6V_s}F_0^{\rm can}$. Min–max for the positive gauge-convolution sandwich and summation of the thermal eigenvalue powers give $Z_h/Z_{-\delta}\le[(1+h)/(1-\delta)]^n$, with the original canonical measure. No pointwise sign assertion is used at negative mass. For any gauge-dependent list of $2k$ rows the same bound is multiplied by their uniform product norm (or the smaller uniform norm of their exterior product). A bounded spectator costs its supremum. The pointwise comparison is for the full alternating tensor's supremum; it does not require a coefficient at the same individual rows to be nonzero at positive mass.

At $k=0$ choose $h=\delta$, taking the continuous endpoint at zero. The exact signed comparison is
$$
 1\le Z_{\rm abs}(-\delta)/Z_{-\delta}
            \le[(1+\delta)/(1-\delta)]^{6V}.
$$
For $0<k<n$ the smallest last bound in (2) uses $h=\max\{\delta,k/(n-k)\}$. When the second value is larger it gives $(1-\delta)^{-n} n^n/[k^k(n-k)^{n-k}]$, including the massless endpoint without a divergent price in $1/\delta$. For $k=n$ take $h\to\infty$ to obtain $(1-\delta)^{-n}$, also giving $Z_{-\delta}\ge(1-\delta)^n\int e^{-\beta E}dH$ directly. These bounds hold at arbitrary finite volume and coupling. On the sharper rare-mode wedge one may also take their minimum with the existing exceptional-weight bound. The extensive thermal comparison alone does not imply a uniform average sign when $V\delta$ grows.
