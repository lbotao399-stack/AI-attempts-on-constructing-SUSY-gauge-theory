# Thermodynamic limit of the signed short-path mass coefficient

OpenAI Codex. Let $m_{*,N}(g)$ be the zero of the [original short-path mass](unpinned_local_mass.md) on an equal-period thermal $N^4$ torus. The [fixed-volume coefficient formula (4)](unpinned_mass_coefficient.md) defines $c_N=\lim_{g\downarrow0}m_{*,N}(g)/g^2$ for every $N\ge3$. Its thermodynamic limit exists and obeys

$$
 |c_N-c_\infty|\le C/N .
$$

In the normalization of (4) use normalized Haar measure $dk/(2\pi)^4$ on the momentum torus $[-\pi,\pi)^4$. Write $l=k+q$ on that torus. With $W,D,t,\Pi$ as in (4), the iterated limit is

$$
 c_\infty=
 \frac{2\displaystyle\int\frac{dk\,dl}{(2\pi)^8}
                     \sum_{p,p'\ {\rm curvature\ planes}}
         \frac{\Pi_{pp'}(l-k)t_{pp'}(k,l-k)}{D(k)D(l)}}
      {\displaystyle\int\frac{dk}{(2\pi)^4}
          \frac{\sum_{\mu\ {\rm axes}}\sin^2k_\mu}{D(k)}} .
$$

**Absolute bounds.** Let $r(k)$ be the largest absolute principal coordinate of $k$ in $[-\pi,\pi)^4$. Expanding the Wilson symbol gives

$$
 68\ge D(k)=2W(k)+2\sum_{\mu<\nu\ {\rm axis\ pairs}}
                   (1-\cos k_\mu)(1-\cos k_\nu)
           \ge (4/\pi^2)r(k)^2 .
$$

The spin trace defining each $t_{pp'}$ has absolute value at most $9(1+\sqrt2)<27$ by the operator norm of the free numerator and each single-plane vertex. The entries of $\Pi$ have magnitude at most one, also at $q=0$. In the thermal grid, $u=Nr(k)/(2\pi)\ge1/2$. The shell $u<1$ contains two modes. At most $8(2j+2)^3\le512j^3$ modes have $j\le u<j+1$ for integer $j\ge1$: one of four coordinates has one of at most two boundary values and each other coordinate has at most $2j+2$ values. Consequently

$$
 \frac1{N^4}\sum_{k\ {\rm thermal\ modes}}\frac1{D(k)}
 \le\frac{1/2+32\sum_{j=1}^{\lfloor N/2\rfloor}j}{N^2}\le7 .
$$

Every grid has average $\sin^2 k_\mu=1/2$ in each direction since $N\ge3$. The normalized denominator in (4) is at least $1/34$, including in the integral limit. The map $(k,q)\mapsto(k,l)$ makes the two thermal momenta independent under uniform counting. Thus already $|c_N|\le2\cdot36\cdot27\cdot7^2\cdot34$ uniformly for all $N$.

**Error of the normalized sums.** Put $h=2\pi/N$ and center cubical cells at $k,l$ on the two thermal grids. The difference $q=l-k$ is on the unshifted grid. In the following bounds all distances are torus distances in the maximum norm, and constants are independent of $N$. For $0\le a<4$, the grid averages of $(r+h)^{-a}$ are bounded by constants depending on $a$ alone on either grid, by the preceding shell count (and the zero cell on the unshifted grid). The same integrability holds for $r^{-a}$ in continuous measure.

Off the three singular sets $r(k)r(l)r(l-k)=0$, the gradient of the summed numerator integrand in the displayed double integral has norm at most

$$
 C\left[
  r(k)^{-3}r(l)^{-2}+r(k)^{-2}r(l)^{-3}
  +r(k)^{-2}r(l)^{-2}\bigl(1+r(l-k)^{-1}\bigr)\right].
$$

Indeed the local numerator trigonometric functions have bounded first derivatives, $|\nabla D(k)|\le C r(k)$, and the curl projector's derivative is at most $C/r(q)$ from its unit vector $\widehat q/|\widehat q|$. At a choice of momentum representative differing by $2\pi$ in axis $i$, the centered plane vertex and the corresponding projector row or column each acquire the same sign if its plane contains $i$. Their contraction is single-valued and smooth across those cuts. On cells with all three central distances greater than $3h$, each distance stays comparable to its value at the center. The shell bounds and independence of $k,l$ therefore uniformly sum all gradient terms except the last mixed product directly. For that one take $F=(r+h)^{-2}$ on the thermal grid and $B=(r+h)^{-1}$ on the unshifted grid. With normalized counting, the correlation $F\star F$ at momentum $q$ averages $F(k)F(k+q)$ over thermal modes. Young's convolution inequality and Hölder's inequality give

$$
 \|F\star F\|_3\le\|F\|_{3/2}^2,\qquad
 |\langle F\star F,B\rangle|\le\|F\|_{3/2}^2\|B\|_{3/2}\le C .
$$

The half-shift in the thermal grid cancels in the correlation. The mean value theorem now bounds the total regular-cell quadrature error by $Ch$.

For cells with $r(k)\le3h$ or $r(l)\le3h$ at their centers, the integrand magnitude bound $C/[D(k)D(l)]$ gives total contribution at most $Ch^2$ to either quadrature or integral. The estimate uses independence and the four-dimensional integral of $r^{-2}$ near zero, or its thermal-grid counterpart with minimum distance $h/2$. For cells with $r(l-k)\le3h$ at their centers, their continuous points satisfy $r(l-k)\le4h$. Pair $F\star F$ with the indicator of this set. Its $L^{3/2}$ norm is at most $C h^{8/3}$ in either counting or continuous measure. On the thermal grid $r^{-2}\le9(r+h)^{-2}$; in the continuous version take $F=r^{-2}\in L^{3/2}$. This bounds all near-diagonal contributions, including the entire $q=0$ tensor with its true harmonic covariance. The one-variable denominator integrand is bounded by one and has gradient at most $C/r(k)$ away from the origin. The same cell argument gives its quadrature error $Ch$. The common lower denominator bound finishes the proof.

This estimates the coefficients after taking weak coupling separately on each fixed lattice. The corresponding remainders $m_{*,N}(g)/g^2-c_N$ still need joint control in $N,g$ to follow the physical refinement of B08 or C14.
