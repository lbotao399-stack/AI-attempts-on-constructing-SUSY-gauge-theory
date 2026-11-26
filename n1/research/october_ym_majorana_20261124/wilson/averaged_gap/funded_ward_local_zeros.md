# Ward zeros on the running mass disk at all interior physical times

Fix a physical period in the October schedule, with side $N$, stiffness $\beta$, volume $V=N^4$, and integers $aN\le t\le bN$ for fixed $0<a<b<1/2$. Use the three undivided polynomials $P$ of the [funded Ward calculation](funded_ward_times.md). Write $k=1$ for the mixing projection and $k=2$ for the Ward numerator or fitting determinant. Let $P^{\rm cut}$ use the [funded tiled restriction](all_real_tiled_sources.md) with $A_N\to\infty$ and $A_N/\beta\to0$. Put $r=\beta^{-1/64}$, the mass scale of the [original complex anchor](../signed_window/critical_mass_true_ward_mass_anchor.md).

In $|m|\le 2r$, the full and restricted zeros of each polynomial at each admitted $t$ can be grouped in common sets of diameter at most $C r\exp(-cA_N/r)$, with the same number of zeros counted with multiplicity in each set. Here $c,C>0$ are independent of $N,t$. The combined real projection of these exceptional sets for any $M_N$ selected times and all three polynomials has length at most $C M_N r\exp(-cA_N/r)$. A real mass outside those projections in the measured disk has the same signs for the full and restricted measurements and a relative error bounded by $\exp(-VA_N/5)$ for each undivided polynomial, at sufficiently large $N$.

**The complex anchor at the actual sides.** Let $Z_r$ be the original signed partition at the positive reference mass $r$ and $Z_{\rm g}$ the pure partition. In the variable $w=m/r$ set $F(w)=P(rw)/(Z_r/Z_{\rm g})^k$. The proof of equations (2)–(7) of the [mass anchor](../signed_window/critical_mass_true_ward_mass_anchor.md) yields, with a common $C_0$,
$$
\sup_{|w|\le40}\log|F(w)|\le C_0 Vr,\qquad
\log|F(w_*)|\ge-C_0 Vr,\qquad |w_*|\le3.
$$
Indeed its compensating power of $m+4$ is $t$, $2t$, or $2t+1$. The hopping tail is bounded by $8^h$ times the appropriate inverse power, with $h=t-1$ or $t$, so every logarithmic spatial sum and hopping cost stays bounded by $CN$. Its lower input at infinity is the [uniform static leading coefficient](funded_ward_times.md). The pure stiffness moment, translated tree and flat thermal inverse estimates in (3)–(7) use only $\beta/\log N$ bounded above and below, and the original single temporal antiperiodic seam. Their constants on this interval are uniform. Specifically the large-disk loss is $C V\beta^{-1/4}/r+CN$, the fixed disk chain and $15/16$ chain cost at most $C r^{-11}$, and
$$
r^{-11}(V\beta^{-1/4}/r+N)\le C Vr.
$$
The resulting point $w_*$ may depend on the time and on the polynomial. For the lower estimate compare the free thermal Pfaffian at $rw_*$ directly with its value at $r$ along their segment in the positive half-plane. The free inverse has trace norm at most $CV$ there, by the four-dimensional thermal mean of the reciprocal Wilson scalar symbol, so the logarithms of their moduli differ by at most $CVr$. The vacuum estimate at $r$ from (3) bounds $Z_r/Z_{\rm g}$ by the free Pfaffian there times $\exp(CV\beta^{-1/4}/r)$. For the disk upper, integrate (7) directly against the pure measure. Its right side is the positive fieldwise Pfaffian at $r$ times $\exp(CVr+C)$, with the source cost bounded by a polynomial in $N,1/r$. Products use independent copies of the same single-column integral. These two estimates give the displayed bounds with this positive reference vacuum throughout. The pure omitted probability $e^{-VA_N/2}$ and the fixed-disk cofactor bound $e^{CV}$ give
$$
\sup_{|w|\le40}\frac{|P(rw)-P^{\rm cut}(rw)|}{(Z_r/Z_{\rm g})^k}
\le e^{-VA_N/3}
$$
eventually, since $40r\le1$ and the even-time compression gives $Z_r/Z_{\rm g}\ge1$.

**Zeros and the zero-free factor.** Jensen's formula centered at $w_*$ on a circle of radius between $28$ and $30$ bounds the number of zeros in $|w|\le16$ by $2C_0Vr/\log(28/19)$. Choose $15<R<16$ with no zero on $|w|=R$, and let $d$ be the number in this disk. For each such zero $\zeta$, counted with multiplicity, divide $F$ by the disk Blaschke factor $R(w-\zeta)/(R^2-\overline\zeta w)$. The resulting zero-free function $G$ has $\log|G|\le C_0Vr$ by the boundary modulus and $\log|G(w_*)|\ge-C_0Vr$. Harnack's inequality for $C_0Vr-\log|G|$ gives $\log|G(w)|\ge-C_1Vr$ on $|w|\le8$, by comparison through the center of the disk. Each Blaschke factor on this last disk has modulus at least $|w-\zeta|/(R+8)$. For the monic polynomial $Q$ whose roots are precisely these $d$ zeros, this gives
$$
|F(w)|\ge e^{-C_2Vr}|Q(w)|\qquad (|w|\le8).
$$
The centered disk and the real coefficients of $P$ make $Q$ real. For $d=0$, $Q=1$ and the full and restricted polynomials are both zero-free on $|w|\le2$ at sufficiently large $N$.

For $d>0$ fix $c>0$ so small that $c\,2C_0/\log(28/19)<1/16$. Choose $\epsilon$ between $\exp(-cA_N/r)$ and $2\exp(-cA_N/r)$ for which $\epsilon^d$ is a regular modulus level of $Q$. On $|w|\le8$ outside $\{|Q|<\epsilon^d\}$,
$$
|F(w)|\ge \exp(-C_2Vr-cd A_N/r)\ge e^{-VA_N/8}
$$
eventually. The [projected Chebyshev bound](physical_ward_plaquette_zeros.md) gives diameter at most $4\epsilon$ for each component. A component meeting $|w|\le2$ lies with its closure in $|w|<8$. On its boundary the normalized perturbation is smaller than $|F|$, and Rouché gives equal counts. Outside those components the same lower excludes additional restricted zeros in the measured disk. For each component meeting the real axis, conjugation pairs its nonreal zeros, so an odd count guarantees at least one real zero in each ensemble.

Project all roots of $Q$ onto the real axis, preserving multiplicities, to obtain a real monic degree-$d$ polynomial. At every point in the real projection of the lemniscate its modulus is at most $\epsilon^d$, since projection decreases distances. The [real sublevel bound](physical_ward_plaquette_zeros.md) bounds the length of that projection by $2e\epsilon$ irrespective of the number of components. Restore $m=rw$ and sum over the three polynomials and the chosen times. The same argument gives the stated relative bound since $1/3-1/8=5/24>1/5$.

**One real mass for every time.** Choose any bounded real $b_N$, any fixed $p\ge1$ and
$$
m_N=-b_N/\beta+x/\beta^p.
$$
On every bounded interval of $x$, these masses lie in $|m|\le2r$ eventually. The exceptional length in $x$ at one mesh is at most
$$
C\beta^p M_N r\exp(-cA_N/r).
$$
At fixed period $\beta/\log N\to11/(3\pi^2)$ and successive sides grow by a factor at least three. In particular, for the entire band $M_N\le N$, the choice $\beta^{63/64}=o(A_N)$ and $A_N=o(\beta)$ makes these lengths summable. One example is $A_N=\beta^{127/128}$. Borel–Cantelli and countable exhaustion in $x$ give, for almost every fixed $x$, eventual sign preservation simultaneously at **every** admitted time on **every** later mesh. For the signed fit $B/D$ the relative error is bounded by $2e^{-VA_N/5}/(1-e^{-VA_N/5})$, since the common vacuum factor cancels within each quotient. This estimate includes the two adjacent integer roundings of $N/3$ in any band containing $1/3$ in its interior. The existence of opposite signs of the physical Ward numerator on a mass interval remains open.

[Stronger count from rooted color-trace cancellation](funded_ward_rooted_pressure.md)
