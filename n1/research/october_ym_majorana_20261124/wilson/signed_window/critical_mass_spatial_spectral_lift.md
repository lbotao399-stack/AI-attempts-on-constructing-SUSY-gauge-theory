# A quadratic mass-volume bound on every signed Wilson cofactor

For the original thermal Wilson–Majorana measure at spatial side $N$ and time length $n\ge3$ use $Z_m$ for its signed vacuum and $Z_{F_k(m)}$ for its absolute degree-$2k$ comass integral. Fix $0<d\le1/4$, $-d<m\le0$ and put $h=m+d$. For all gauge stiffnesses and all original source degrees, including the first and the saturated degree,
$$
 \frac{Z_{F_k(m)}}{Z_m}\le h^{-k}
    \exp\!\left[Cnd(1+N^3d^{3/2})
                  \left(1+h^{-1/2}+\frac1{nh}\right)\right].             \tag{1}
$$
At cubic physical logarithmic running $\beta=4\log N/K$ and every prescribed $|m|\le M/\beta$, given $M\ge0$ fixed, this yields for all sufficiently large $N$
$$
  1\le Z_{\rm abs}/Z_m\le\exp(C_M N^4/\beta^2),\qquad
       Z_{F_k(m)}/Z_m\le\beta^k\exp(C_M N^4/\beta^2).                  \tag{2}
$$
No separation of the gauge configurations into likely and unlikely sets enters the estimate. The cost in (2) remains extensive at a fixed nonzero multiple of the squared gauge coupling.

**Spatial spectral lift.** At each fixed spatial field let $W_s$ be the half covariant spatial Laplacian acting identically on spin. Let $P_s=1_{[0,d]}(W_s)$ be its spectral projection and add $dP_s$ to the spatial diagonal block of the original fermion operator at that slice. The matrix is in general nonlocal within a slice. It is time local, gauge covariant, real on the adjoint color fibers, spin independent and parity preserving. The same change at every time defines a comparison Pfaffian $P_{\rm aux}>0$. Indeed with $W_t$ the half temporal covariant Laplacian including the temporal seam, the new spacetime matrix has Hermitian part
$$
       H=m+W_s+dP_s+W_t\ge hI+W_t .
$$
Here the spatial terms are block diagonal in time. Positivity of the real Pfaffian follows by increasing the scalar mass from $m$ to a sufficiently large positive value on each field with no crossing. The original orientation is used.

At each time $\operatorname{rank}P_s\le C(1+N^3 d^{3/2})$. In fact the spatial covariant heat kernel on its diagonal is bounded by the free one times the fixed fiber dimension, by the unitary random-walk expansion. Its trace at time $1/d$ bounds the rank times $e^{-1}$. The free torus trace is the cube of $\sum_{j=0}^{N-1}\exp[-(1-\cos(2\pi j/N))/d]$, at most $C(1+N\sqrt d)^3$ by the quadratic lower bound on $1-\cos$ in centered coordinates. This proves the rank statement with enlarged constant.

**Vacuum denominator.** In the original coherent transfer $B_m=1+m+W_s$ is the spatial occupation matrix. It commutes with $P_s$ and is at least $(1+m)I$. In its eigenbasis the ratios of the modified to original eigenvalues of $\det B_m\,\Gamma(B_m^{-1})$ are products of at most $\operatorname{rank}P_s$ factors in $[1,1+d/(1+m)]$ on unoccupied modes. The two pair shears are unchanged because the change acts in the spin-independent symmetric spatial block. Thus the full original Fock density $F_m$ and its modification obey
$$
 F_m\le F_{\rm aux}\le\exp[C d(1+N^3d^{3/2})]F_m
$$
on every spatial field. The degrees in this rank count include the canonical spin and color multiplicities. Electric conjugation and gauge projection preserve the order, and scalar min–max on the positive transfer spectra gives the same bounds for $Z_{\rm aux}/Z_m$ with exponent multiplied by $n$. This comparison uses the [actual signed thermal denominator](rare_spatial_boxes_negative_gap.md).

**Cofactors in the full time direction.** Put $P=\bigoplus_t P_s(t)$. In the [balanced exterior-power comparison](arbitrary_time_signed_cofactor.md), removing $dP$ costs at most $\exp(Cd\operatorname{Tr}(P H^{-1} P))$ simultaneously at all degrees, as well as the missing-pair factor $h^{-k}$. This algebra uses only that $P$ is an orthogonal projection; the proof by factoring $H^{1/2}(I+iJ)H^{1/2}$ and applying exterior singular-value bounds is unchanged on singular original fibers. The projection is block diagonal in time. The diagonal time block of $(h+W_t)^{-1}$ at a single slice has operator norm at most
$$
      \frac1n\sum_{\substack{j=0,\ldots,n-1\\\mathrm{temporal\ momenta}}}
          \frac1{h+1-\cos(2\pi j/n)}
          \le C\left(h^{-1/2}+\frac1{nh}\right).
$$
Indeed time transport is unitary along each independent spatial site. Each returning temporal walk is bounded by the corresponding periodic scalar walk, irrespective of its holonomy or the seam sign. The stated upper follows by isolating the zero mode, comparing the other denominators to $h+c j^2/n^2$ in centered momenta, and integrating the decreasing function. Inverse order from $H\ge h+W_t$ now gives at most this scalar times the sum of the time-block ranks in $\operatorname{Tr}(P H^{-1}P)$. Together with the true-vacuum transfer comparison this proves (1). For (2) use $d=(2M+1)/\beta$ and $n=N$; the same argument permits $m\ge0$ up to $M/\beta$, as all lower bounds and transfer costs then improve. In particular $h\ge1/\beta$. Absolute integration is compatible with any bounded gauge spectator. The estimate applies at the prescribed mass independently of a supersymmetry Ward fit.
