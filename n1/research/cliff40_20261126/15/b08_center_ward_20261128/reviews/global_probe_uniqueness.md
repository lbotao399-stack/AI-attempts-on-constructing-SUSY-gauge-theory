# Global uniqueness on the original bare-mass interval at large fixed period

For every sufficiently large prescribed $N$ and every sufficiently small positive $g$ at that period, each probe $(1-u)\chi^E+u\chi^B$, $0\le u\le1$, has **exactly one simple Ward root on the entire original interval** $[-1/2592,1/2592]$. The same coupling interval works for every $u$ at that period. Every such bare root satisfies
$$
                 -2^{60}/N^4 < m_{*,N}(u,g)<0 .                          \tag{1}
$$
The compact reference already obeys the exclusion (1) for every separated period $3\mid N$, $N\ge9$, whenever a root exists. The negative-mass estimate below rules out additional zeros in the mass region between the critical $N^{-4}$ scale and the fixed negative endpoint. The earlier [compact root theorem, (8)](../../b08_physical/determinant/sources/compact_ward_root.md) gives local uniqueness in the critical window.

**Uniform sign away from the critical window.** Use the two scalar sums $\sum p Ea Dz$ and $\sum p Ba Dz$ of the [split trace formula](probe_root_dependence.md), and put $F_0=|\log(1+m)|$. For every $-1/2592\le m<0$, the sum of all *positive* nonzero-mode contributions to either scalar sum is bounded by
$$
                        2^{59}N^{-8}e^{-tF_0},\qquad t=N/3.               \tag{2}
$$
Indeed $b-\cosh\omega_f\le w^2/b<2w^2$: the two negative-mass terms $2m(1+w)+m^2$ in the scalar numerator have nonpositive sum, and $\sum_i(1-\cos k_i)^2\le w^2$. The identities in the [endpoint proof](all_period_negative_endpoint.md) hold throughout this interval, giving $\omega_f\ge F_0$, $\sinh\omega_b/\sinh\omega_f<6$, $B\le E\le3\sinh^2\omega_b$, $\cosh\omega_b\le7$, $\cosh\omega_f<6$, and $b>1/2$. At a nonzero centered mode with maximum absolute integer momentum label $l\ge1$, $N\omega_b\ge2l$, $N\sinh\omega_b<24l$, and $N^2w\le6\pi^2 l^2<60l^2$.

Insert these in the image sum (15) of the [reference determinant](../../b08_physical/determinant/all_period_reference_determinant.md), keeping the positive scalar bound $a\le2w^2/\sinh\omega_f$. Since $1-e^{-N\omega_b}>1/2$, the positive part of this mode costs at most
$$
 \frac{3\cdot2\cdot2\cdot3\cdot2\cdot4(6\cdot6+7)}{N^3}
 (\sinh\omega_b)w^2e^{-t\omega_b-tF_0}
 <2^{14+17}N^{-8}l^5(3/5)^l e^{-tF_0}.
$$
Here $4$ bounds both-image products after removing the common exponential and $24\cdot60^2<2^{17}$. The shell multiplicity is at most $26l^2<2^5l^2$. For $q=3/5$,
$$
 \sum_{l\ge1}l^7 q^l
 \le 7!\sum_{l\ge1}\binom{l+6}{7}q^l=\frac{7!q}{(1-q)^8}<2^{23}.
$$
This gives (2) on the full spatial grid. At spatial zero the magnetic scalar sum contains $6[(1+m)-(1+m)^{-1}]U/N^4$, and the electric scalar sum contains twice this value. As $U\ge e^{-tF_0}/4$, each zero-mode contribution is strictly less than $-3|m|e^{-tF_0}/N^4$. It follows that
$$
 \sum pEa Dz,\quad\sum pBa Dz
   <-2|m|N^{-4}e^{-tF_0}\qquad(-N^4m\ge 2^{60}).                        \tag{3}
$$
The estimates retain the compact harmonic mode with its signed normalization.

**All probes and all masses.** By the [twelve primitive traces](split_probe_roots.md), the original mixed-probe numerator is exactly
$$
\begin{aligned}
 &(1-u)^2\left(\sum pEa Dz\right)\left(\sum pBr Dy\right)\\
 &+u(1-u)\left[
    \left(\sum pEa Dz\right)\left(\sum pB Dx\right)
   +\left(\sum pBa Dz\right)\left(\sum pE Dx\right)\right]\\
 &+u^2\left(\sum pBa Dz\right)\left(\sum pBr Dy\right).
\end{aligned}
$$
The $Dx,Dy$ factors are strictly positive because the nonzero axial mode has $E,B,r>0$. Thus (3) excludes all zeros on the indicated negative mass interval, uniformly in the probe. At $m\ge0$ both scalar sums are strictly positive by the axial mode and the scalar formula (32) of the reference determinant, so the displayed numerator is positive. These two sign conclusions use no division by a determinant.

Take $M=2^{60}+1+\beta_B$, where $\beta_B$ is the magnetic coefficient in the compact root theorem. The [uniform probe root calculation](probe_root_dependence.md) gives one simple root on $[-M/N^4,0]$ for every $u$, for all sufficiently large fixed $N$ and all sufficiently small $g$ at that $N$. On the remaining negative interval up to $-2^{60}/N^4$ and the nonnegative interval, the strict signs just established persist at small positive $g$: at each fixed $N$ the two corresponding products of closed mass and probe intervals are compact, and the normalized six rows converge uniformly there, by the [signed compact residue, §1](../../b08_physical/determinant/sources/compact_ward_root.md) and affine probe dependence. At the simple root the determinant is positive by the same critical-window theorem. This proves global uniqueness and (1). The original coupling $g_N^2=K_0/\log N$ requires a further estimate on the dependence of the interacting comparison on $N$.

The [exact checker](check_global_probe_uniqueness.py) expands the quadratic numerator and verifies the rational shell constants used in (2).
