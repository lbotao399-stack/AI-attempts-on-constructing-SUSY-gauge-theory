# A small smooth site weight at physical Yukawa coupling

The [rank-resolved observable](sqcd_window.md) is continuous but has corners at multiple singular values. Here we give a smooth, strictly positive, site-local option. As an observable it is used in the original law. As an extra factor in the action it defines a **different** discretization. It can be chosen arbitrarily close to one at each site, with no change of the Taylor series at the scalar origin, and with exactly the same leading large-squark vacuum and all the leading scaled moments. For this modified action the ordinary unscaled word has a nonzero coefficient at order $t^\Delta$ for a common generic choice, including at $y=g/\sqrt2$. The proof does not use an exception in the prescribed ratio $y/g$.

## 1. A smooth residual norm

Keep the hypotheses and notation of [Scalar window sections 1–3](sqcd_window.md). At a single site use the elementary symmetric functions $e_j(Z)$ of the squared singular values of $Z$, with $e_0=1$. They are polynomials in the real entries by the coefficients of $\det(1+h Z^\dagger Z)$. For $r=N-2$ put
$$
        q_r(Z)=\begin{cases}
                e_1(Z),&r=0,\\
                e_{r+1}(Z)/(1+e_r(Z)),&r>0,
              \end{cases}
       \qquad \Theta_x=q_r(Q_x)+q_r(P_x),\quad
       u_x=\|Q_x\|^2+\|P_x\|^2 .
$$
This uses no spectral choices. For $\alpha>0$ and $0<\delta<1$ define
$$
       w_\alpha(x)=
       \begin{cases}
         \exp[-\alpha\Theta_x-1/(\alpha^2 u_x)],&u_x>0,\\
         0,&u_x=0,
       \end{cases}\qquad
       F_{\alpha,\delta}=\prod_x(1+\delta w_\alpha(x)).             \tag{1}
$$
The factor at each site belongs to $[1,1+\delta]$ and its difference from one is smooth and flat at zero. This follows from the usual flat exponential in $u_x$ and the strictly positive polynomial denominators. Every finite derivative has polynomial growth, since the flat exponential bounds each inverse power near zero. Both species enter symmetrically. The site functions are invariant under gauge rotations, the two special unitary flavor rotations and the axial tests. When $N=2$ they depend only on the full site norm and preserve the larger two-color flavor symmetry.

Two limits determine the effect.

* In the surviving patches of index $j$, $\Theta_x\to\|w_x\|^2$ in (8) of [Two colors](sqcd_two.md). Indeed the largest $r$ squared singular values are of order $t^{-1}$, and the next ones converge by (4) of Scalar window. The term containing all the large ones dominates $e_r$ when $r>0$. In $e_{r+1}$ divide by their same product. What remains is the sum of the small ones plus $O(t)$ on compact patches. If $r>0$, $u_x\to\infty$ at every site. For $r=0$ one has exactly $\Theta_x=u_x=\|w_x\|^2$.
* In the ordinary vacuum patches of [Small mass (2)–(3)](higgs_limit.md), at least one of the two scaled matrices at the root has rank $\ge r+1$. In fact $QQ^\dagger-PP^\dagger$ is scalar. If the scalar is nonzero one species has full row rank, and otherwise their ranges agree and their joint rank is at least $N-1$. This property holds at the principal points in that theorem and the other scaled sites converge up to gauge. For that species $q_r$ diverges, since $e_{r+1}$ has a strictly positive leading coefficient of order $t^{-r-1}$ and $e_r$ has order $t^{-r}$. Thus $F_{\alpha,\delta}\to1$ in these patches.

By boundedness at fixed volume and the original absolute tightness, insertion of (1) leaves unchanged $t^{m_{\rm vac}}Z(t)$ in the limit, including its version with the absolute value of the spin integral. It also leaves unchanged every leading coefficient with the scaled scalar, spinor, gauge and algebraic partner insertions of Small mass section 6. Its expectation tends to one. For a modified vacuum this gives positivity for sufficiently small $t$, with no new denominator hypothesis in this regime.

## 2. A polynomial with nonzero top coefficient

For the original $\mathcal O$ define the modified expectation by a single denominator
$$
         \langle\mathcal O\rangle'_t
            =\frac{\langle F_{\alpha,\delta}\mathcal O\rangle_t}
                   {\langle F_{\alpha,\delta}\rangle_t} .
$$
The limit $J(\alpha,\delta)=\lim_{t\downarrow0}t^{-\Delta}\langle\mathcal O\rangle'_t$ is a real polynomial in $\delta$ of degree at most $V$ for each fixed $\alpha$. Its coefficients are real analytic in $\alpha>0$. More explicitly, take the integral (5) of Scalar window with the joint test
$$
    \prod_x(1+\delta f_\alpha(\|w_x\|^2)),\qquad
    f_\alpha(s)=
       \begin{cases}
          e^{-\alpha s},& r>0,\\
          e^{-\alpha s-1/(\alpha^2s)},&r=0,\ s>0,\\
          0,&r=0,\ s=0 .
       \end{cases}                                                  \tag{2}
$$
The section 1 limits justify this calculation before any division. The leading changed term is independent of all the neutral displacements so the circular integration in Two colors still applies. The denominator tends to one. Reality is by the same conjugation of the residual integral. For analyticity take a complex neighborhood of any positive $\alpha$ with $\Re\alpha,\Re\alpha^{-2}>0$ and use bounded convergence of the analytic integrands with the fixed integrable majorant from Two colors.

The coefficient of the top monomial has a strict large-strength limit. With $p$ and $D(0)$ as in [Scalar window (2), (7)](sqcd_window.md),
$$
             \lim_{\alpha\to\infty}\alpha^p
                              [\delta^V]J(\alpha,\delta)
                                      =\Gamma(p)D(0)>0 .            \tag{3}
$$
At $r>0$ this is the Laplace estimate there. For $r=0$ put $w=\alpha^{-1/2}\xi$ in the top term. The factors $e^{-\alpha\|w_x\|^2}$ yield $e^{-\|\xi\|^2}$ and the other factors are $e^{-1/(\alpha\|\xi_x\|^2)}\to1$ off null sets. The remaining powers after multiplying by $\alpha^p$ are $\alpha^{-\ell}$ with the indexing in (6) of Scalar window. The Gaussian times a fixed polynomial dominates, giving the identical leading coefficient.

Consequently for any given countable list of the stated fixed problems one can choose a **single** $\alpha>0$ outside a countable subset, in any open interval, and then a **single** $0<\delta<\delta_0$ outside a countable subset, for which every $J(\alpha,\delta)$ is nonzero. Here $\delta_0$ is arbitrary in $(0,1]$. Indeed each top coefficient is a nonzero real analytic function with a discrete zero set. For the chosen $\alpha$ each remaining polynomial excludes at most $V$ strengths. One may include a prescribed positive coupling per box, the exact ratio $y=g/\sqrt2$, and arbitrarily many fixed words and profiles in the countable list. For one problem the same argument gives nonvanishing for all sufficiently small positive $\delta$ at each good $\alpha$. This is not a uniform lower bound over couplings, volumes or words.

## 3. Cost to the Ward identity

As an insertion, (1) belongs to the original weighted integral and no term is added to its action. As a bare site weight, include in the scalar exponent the real addition
$$
            \mathcal U=\sum_x\log(1+\delta w_\alpha(x)).
$$
It changes the scalar force. For any of the odd field laws $s$ in [Matter BV](matter_bv.md) or its [off-shell version](off_shell.md), its new term in the variation of the positive exponent is
$$
  s\mathcal U=\sum_{x:u_x>0}
          \frac{\delta w_\alpha(x)}{1+\delta w_\alpha(x)}
             \left(-\alpha\,s\Theta_x+
                      \frac{s u_x}{\alpha^2 u_x^2}\right).
$$
The zero-site continuation is smooth. Use ordinary polynomial and quotient differentiation, or differentiate $\det(1+hZ^\dagger Z)$ by cofactors. The $s$-table itself and the spin force are unchanged, as is the spinor Hessian. In the compact weighted identity the new term is therefore included before any source differentiations. Its Taylor jets at the scalar origin vanish. This last statement alone gives no weak-coupling universality claim. A bounded change per site also gives no bound close to one for the product as the volume grows.

[Finite checks](check_sqcd_window.py) cover the smooth replacement, both limiting strata and the large-strength power. The onset of nonvanishing for the unrestricted word in the **original** action at all couplings remains a different question.
