# The torus factor in a component background

Use [Component sum](component_sum.md), in particular the **probability** normalization in (7). This calculation is independent of the interacting estimates for the simple factors. Take equal even sides $n$, $V=n^4$, physical period $D$, spacing $a_{\rm lat}=D/n$ and the torus coupling $e=e(n)>0$ tending to zero faster than every inverse power of $n$ at fixed $D$, as in [Connected groups (2)](connected_groups.md). Write $a$ for a commuting quadruple of components. Let
$$
   T=E/\Lambda,\quad r=\dim E,\quad
   E_a=\bigcap_\mu\ker(\alpha_{a_\mu}|_E-1),\qquad r_a=\dim E_a .
$$
Use $\Lambda=\ker\exp$ including the angular periods. The inner product on $E$ is that of the chosen invariant sum of character chords. Write $u$ for the covolume of $\Lambda$. Use the corresponding product Euclidean measures throughout.

**Selection at the first limit.** Relative to the trivial component, zero central shift, the terms in the torus integral which do not vanish faster than all powers have
$$
        a\in\operatorname{Hom}(\mathbb Z^4,K),
        \qquad K=\ker(F\longrightarrow\operatorname{Aut}(T)),
        \qquad [C_T]=0\in H_a^2(T).                               \tag{1}
$$
Here $C_T$ is the torus part of the actual correction $C$ in Component sum (6). For (1) the integral on local corrected fields and adjoint spinors is exactly the untwisted torus integral. The vanishing in the other terms holds for every fixed list including spin zero-mode saturations, differences, and the Wick subtractions of Connected groups that have at most polynomial cost in $n$ on rescaled fields. All comparisons are to a common, **empty**, positive untwisted integral. No singular twist is normalized separately.

In particular for a purely toral identity component, a component acting by a reflection of the Lie algebra is absent from the limiting holonomy sum. Its action still imposes a symmetry on the local field algebra. Even with trivial action on $T$, the obstruction to commuting lifts of the four holonomies can remove a term.

## 1. Haar density and periods

Use the real, integral and torus versions of the cellular complex of Component sum (8), both on the $n$-subdivision and on one cell in each axis. Denote the fine differential by $d_k$ from degree $k$. With the Euclidean inner product on cochains put
$$
   \mathcal V_k=\operatorname{im}_{\mathbb R}d_{k-1},\quad
   \mathcal H_k=\ker d_k\cap\mathcal V_k^\perp,\quad
   \Lambda_k=C^k_a(\Lambda),\qquad b_k=\operatorname{covol}
                                      (\mathcal V_k\cap\Lambda_k).
$$
Here $C^k_a$ denotes a cochain group, distinct from the plaquette correction. The image of torus links under the coboundary is the connected subtorus $\mathcal V_2/(\mathcal V_2\cap\Lambda_2)$, by lifting each link. Haar pushes to its probability Haar. Translating by $C_T$ changes the support to a coset and leaves the density **$b_2^{-1}$** on each piece of every small logarithm chart.

Shrink the torus cap once so sums of six transported small logarithms cannot give a nonzero element of $\Lambda$. The corrected logarithms $Y$ are real closed on the support since $d_a C_T=1$ in torus notation. Thus there are no terms unless $[C_T]$ lifts to $H^2_a(E)$, equivalently unless its connecting class in $H^3_a(\Lambda)$ vanishes. For a lift, take its harmonic representative $h$. The complete set is the intersection of the cap with
$$
           \bigsqcup_{\xi\in\mathcal L_2}
                      (\mathcal V_2+h+\xi),\quad
   \mathcal L_k=\operatorname{proj}_{\mathcal H_k}
                               (\ker d_k\cap\Lambda_k).             \tag{2}
$$
Indeed equality of torus classes says exactly that the difference of real representatives is real exact up to a lattice cochain. Closure then makes this lattice cochain closed. This proves the reverse inclusion as well. The index of integral boundaries in saturated boundaries does **not** count extra sheets in (2).

In a parallel frame lifted to the universal cover, the complex Fourier modes have momenta $2\pi(j+\theta)/n$ for the joint eigenphases $\theta\in(\mathbb R/\mathbb Z)^4$ of the four commuting orthogonal actions on $E_{\mathbb C}$, counted with multiplicity. At momentum $p$ the differential is exterior multiplication by $(e^{ip_\mu}-1)_\mu$. Thus harmonic $k$-cochains are constant with values in $E_a$, with dimension $\binom4k r_a$. By the subdivision map in Component sum, a harmonic one-cell class $w$ at degree $k$ has harmonic representative $w/n^k$ in the fine lattice. Integrating this representative over a subdivided coordinate cell recovers $w$. Its norm is $n^{2-k}|w|$. In particular the affine lattice of harmonic representatives in (2) is **isometric** to that on the one-cell complex. We can and do use fixed one-cell classes for every $n$, as allowed by (5)–(8) there. It has a site-count independent gap from zero if $[C_T]\ne0$, and contains zero once if $[C_T]=0$.

## 2. The covolume and the Laplacian

Put $z_k=\operatorname{covol}(\ker d_k\cap\Lambda_k)$, $h_k(n)=\operatorname{covol}\mathcal L_k$, $\tau_k=|\operatorname{tors} H^k_a(\Lambda)|$, and $J_k$ equal to the product of the positive singular values of $d_k$. Use volume one in dimension zero. Orthogonal projection of a lattice along a rational subspace divides the volume by that of the kernel lattice, as seen by extending an integral basis of the saturated kernel. Consequently
$$
  z_k=b_k h_k(n),\qquad
  b_{k+1}\tau_{k+1}=\operatorname{covol}(d_k\Lambda_k)
                        =J_k\,u^{\binom4k V}/z_k .                  \tag{3}
$$
The saturation index is $\tau_{k+1}$ since the kernel of integral-to-real cohomology consists of torsion. The subdivision calculation gives
$h_k(n)=n^{(2-k)\binom4k r_a}h_k(1)$ and preserves $\tau_k$. Applying (3) twice gives
$$
    b_2(a,n)=\frac{J_1}{J_0}u^{3V}
                   \frac{h_0(n)\tau_1}{h_1(n)\tau_2}
            =u^{3V} n^{-2r_a} c_a\,\det{}'\Delta_{0,a},\qquad
    c_a=\frac{h_0(1)\tau_1}{h_1(1)\tau_2}.                         \tag{4}
$$
Indeed each nonzero mode has one, respectively three, positive singular values $\sqrt{K(p)}$ for $d_0,d_1$, where $K(p)=4\sum_\mu\sin^2(p_\mu/2)$. This $K(p)$ is the symbol of the scalar Laplacian $\Delta_{0,a}=d_0^*d_0$, unrelated to the subgroup $K$ in (1). Thus $J_1/J_0=\det{}'\Delta_{0,a}$ and $p_a:=\dim\mathcal V_2=3(Vr-r_a)$. For the trivial tuple $\mathbf1$ one has $c_{\mathbf1}=u^{-3}$. For one circle and a single inverting axis the one-cell differential is exterior multiplication by $-2$ times the first basis vector. Then $\tau_1=2,\tau_2=8$, $c_a=1/4$.

Write $D_\theta(n)=\prod_{j}' K(2\pi(j+\theta)/n)$ on one $n^4$ grid, omitting only an actual zero. For $\theta\ne0$ put
$$
 \begin{split}
   \mathfrak c_\theta(n)&=\frac{D_0(n)}{n^2 D_\theta(n)},\\
   \log\mathfrak c_\theta
    &=-\int_0^\infty\left[
       \sum_{j\in\mathbb Z^4}
        \left(e^{-4\pi^2 t|j|^2}-e^{-4\pi^2 t|j+\theta|^2}\right)
                                  -1+e^{-t}\right]\frac{dt}{t}.
 \end{split}                                                       \tag{5}
$$
Then $\mathfrak c_\theta(n)\to\mathfrak c_\theta\in(0,\infty)$. For the finite logarithm use the same formula with the heat sums on the two finite grids with energies $n^2K$. This is the integral for log ratios with the zero omitted and a unit eigenvalue supplied. The large $t$ bound after removing 1 is exponential by $n^2 K\ge c|j+\theta|^2$ in centered representatives. For $t\le1$ the difference of the two complete traces is $O(t)$ by [Volume (9)](sqcd_volume.md). Its proof uses only the bound two on nonconstant phase differences after taking the Fourier coefficients at $n\mathbb Z^4$, hence applies to every shift here. Dominated convergence proves (5). All constants may be taken simultaneously for the finitely many shifts used. In particular the powers of $n$ cancel exactly:
$$
           \frac{b_2(a,n)}{b_2(\mathbf1,n)}
               =\frac{c_a}{c_{\mathbf1}}
                  \prod_{\theta\ne0}\mathfrak c_\theta(n)^{-1}.
                                                                    \tag{6}
$$

## 3. The small coupling comparison

Remove the weight at the identity on every face, common to the tuples. Call the bosonic integral $B_{a,C_T}(e)$. The negative log of the single-face weight ratio on the cap has lower bound $c|Y|^2/e^2$, since the chord is faithful and the convolution is maximal at zero by Cauchy–Schwarz. In a fixed smaller neighborhood it is
$$
              |Y|^2/(2e^2)+O(|Y|^4/e^2+|Y|^2).
$$
This uses the chord metric and the smooth positive even collar only. No global log-concavity assumption is needed. From (2)–(6), if $[C_T]=0$,
$$
 \boxed{\displaystyle
    \frac{B_{a,C_T}(e)}{B_{\mathbf1,0}(e)}
      =(\sqrt{2\pi}\,e)^{3(r-r_a)}
          \frac{c_{\mathbf1}}{c_a}
                \prod_{\theta\ne0}\mathfrak c_\theta(n)
                        (1+O(n^{-\infty})).}                       \tag{7}
$$
Here $O(n^{-\infty})$ means a bound by $C_j n^{-j}$ for each fixed $j$. For $[C_T]\ne0$ the ratio is $O(\exp[-c'/e^2])$ for some $c'>0$.

To see these errors, on each nonzero harmonic sheet use the quadratic bound and integrate in $\mathcal V_2$. Compared with $(\sqrt{2\pi}\,e)^{p_a}/b_2$, the cost is at most
$\exp(CV-c\|h+\xi\|^2/e^2)$, summable by the fixed harmonic lattice and gap. On the zero sheet outside $\|Y\|_2\le e^{3/4}$ use half the quadratic bound to get $\exp(CV-c/\sqrt e)$. Both errors have the stated decay. On the remaining ball the **total** log error is $O(e)$ by $\sum|Y_p|^4\le\|Y\|_2^4$. The whole ball is in the smaller neighborhood for large $n$. The standard Gaussian in $Y/e$ on $\mathcal V_2$ has the same negligible tail outside the ball. This proves (7). With polynomial insertions in $Y/e$, half a quadratic bound controls all tails and the Gaussian moments on the ball cost at most polynomial powers of $n$. The power of $e$ in the main term of (7) is a rank difference. There is no power proportional to $V$ left in the ratio.

## 4. Spin determinant and zero modes

Put $\sigma=(1/2,1/2,1/2,1/2)$, $\varphi=\theta+\sigma$ modulo one. On the torus Lie algebra the spin hops are flat and do not see the torus link variables. For the oriented half-overlap of [Regulator](regulator.md), put
$$
 W(p)=K(p)/2-1,\quad
 \omega(p)^2=W(p)^2+\sum_\mu\sin^2 p_\mu,\qquad
 d(p)=\frac12(1+W(p)/\omega(p)).
$$
At momentum $p$ the four singular values are $\sqrt{d(p)}$. Write $P_\varphi(n)=\prod'_j d(2\pi(j+\varphi)/n)$. By reality, orthogonality and the orientation test (4) there the empty Pfaffian is $\prod_\theta P_\varphi(n)$ when every $\varphi\ne0$, and zero otherwise. If any $\varphi=0$ there are four zero modes per such joint eigenvector and $\prod_\theta P_\varphi(n)$ is the product of positive skew singular values taken once per pair. Directly,
$$
 \frac{P_\varphi(n)}{P_\sigma(n)}
 =\begin{cases}
   \displaystyle\frac{\mathfrak c_\sigma(n)}{\mathfrak c_\varphi(n)}
                           (1+O(n^{-2})),&\varphi\ne0,\\[4pt]
    4n^2\mathfrak c_\sigma(n)(1+O(n^{-2})),&\varphi=0 .
   \end{cases}                                                      \tag{8}
$$
For the error, $\log(d/K)$ extends continuously at zero with value $\log(1/4)$. Its difference from that value has derivatives of order $k$ bounded by $C_k|p|^{2-k}$ near zero, by the quadratic expansions with fourth order remainders and the lower bound on $K$. The symbol is smooth elsewhere, also at the other sine zeros. A smooth dyadic partition near zero gives Fourier coefficient bound $C(1+|m|)^{-6}$: each shell of radius $s$ costs $C_j s^6(1+s|m|)^{-j}$ for $j>6$. Thus the difference of its complete grid sums is $O(n^{-2})$ by aliasing. Omitting the periodic zero subtracts $\log(1/4)$ once, proving the factor four.

For any fixed number of spin insertions the oriented minors divided by $P_\sigma(n)^r$ grow at most polynomially. Indeed an orthonormal skew decomposition supplies each required zero vector once, and the omitted positive skew singular values have inverse at most $C n$. Expanding a fixed exterior power costs at most polynomially many terms. Equivalently use the normalized wedge of the kernel and Wick contractions with the orthogonal pseudoinverse. This proof works even where the empty Pfaffian vanishes. In smeared physical spin variables, one missing joint mode requires four zero vectors of normalization $n^{-2}$ each, each multiplied by $(\sqrt2 a_{\rm lat}^{3/2})^{-1}$. Their product is $O_D(n^{-2})$ on fixed test sums with the volume measures. This also explains the possible $n^2$ in (8).

Equations (7) and (8) now prove (1). In the surviving case $r_a=r$ the four orthogonal actions are the identity. The torus correction is a coboundary, so a torus link translation removes it exactly from the corrected fields and weights while leaving all spin hops unchanged. This is a change of variables for the term **upstairs** in Component sum (7). No simultaneous choice of a lift of the entire gauge group extension is required. The untwisted Gaussian and Wick limits then apply in the invariant metric. The argument uses no limit interchanging $D$ and $n$.

## 5. A fourth-order correction from the half-overlap

For any nonzero $\theta$ let $\delta_\theta$ denote the complete grid sum at zero shift minus that at shift $\theta$, at the size $n$ in question. Let $B=\log(d/K)$ with its continuous value at zero. Put $b_\theta(n)=\delta_\theta B$. There is a faster formula for the constant in (5):
$$
       \log\mathfrak c_\theta
             =\log\mathfrak c_\theta(n)-\tfrac13 b_\theta(n)+O(n^{-4}),
     \qquad
       b_\theta(n)=\log\frac{P_0(n)}{4n^2\mathfrak c_\theta(n)P_\theta(n)} .
                                                                    \tag{9}
$$
For example at $\theta=\sigma$ and $n=36$, the uncorrected number is about $0.11438828$ and the corrected value about $0.11495531$. The limit from [Volume section 3](sqcd_volume.md) is $0.11494357\ldots$.

Here is a proof by doubling. For a periodic symbol put $Lf(p)=\sum_{s\in\{0,1\}^4}f(p/2+\pi s)$. The difference $R=L\log K-\log K$ extends continuously with value $-\log4+\sum_{s\ne0}\log K(\pi s)$ at zero. Thus for $f_n=\log\mathfrak c_\theta(n)$ one has exactly
$$
                  f_{2n}-f_n=\delta_\theta R,\qquad
                  b_\theta(2n)=\delta_\theta LB.
$$
The first equality uses the omitted zero and the change of $n^2$ in (5). Write $P_4=\sum_\mu p_\mu^4$, $s_2=|p|^2$. Up to smooth terms, near zero
$$
       R=\frac{P_4}{16s_2}+O_{\rm der}(|p|^4),\qquad
       B=-\frac{P_4}{4s_2}+O_{\rm der}(|p|^4).
$$
Here the order drops by one per derivative. Indeed $K=s_2-P_4/12+O_{\rm der}(|p|^6)$, $\omega^2=1+(s_2^2-P_4)/4+O_{\rm der}(|p|^6)$ and $d=K/4+(s_2^2-P_4)/16+O_{\rm der}(|p|^6)$. Consequently $R+B/4$ and $LB-B/4$ have only fourth order remainders modulo smooth functions. The coefficient estimate in section 4 gives $O(n^{-4})$ for their grid differences by using decay of order eight. Thus $f_{2n}-f_n=-b_\theta(n)/4+O(n^{-4})$ and $b_\theta(2n)=b_\theta(n)/4+O(n^{-4})$. The difference $f_n-b_\theta(n)/3$ changes by $O(n^{-4})$ on doubling and tends to $\log\mathfrak c_\theta$. Summing on the doubling sequence proves (9).

## 6. Two small examples

* For $O(2)$ take a quadruple containing one reflection and three identities. With $u$ the period in chord length, the bosonic ratio is asymptotic to
$4u^{-3}(\sqrt{2\pi}\,e)^3\mathfrak c_{(1/2,0,0,0)}$.
With reflections in all four directions, the spin grid is periodic and the empty term is exactly zero. The four-spin numerator is still suppressed. The same local projection is imposed by the nonidentity component for the nonsplit double cover with component representative squaring to $-1$.
* For $(T\times Q_8)/\langle(-1,-1)\rangle$ with $T$ a circle, the component action on $T$ is trivial. Two independent quaternion components give a commutator $-1$, so $[C_T]\ne0$. Only quadruples of rank at most one in $\mathbb Z_2^2$ survive. There are $1+3(2^4-1)=46$ out of $4^4$. Their common local integral cancels in normalization.

See [the tests](check_component_torus.py) for the covolume, saturation index and grid calculations.
