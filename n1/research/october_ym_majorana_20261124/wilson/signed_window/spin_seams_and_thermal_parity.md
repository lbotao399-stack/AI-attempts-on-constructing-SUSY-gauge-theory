# All spin seams and the odd thermal sector on physical refinement

OpenAI Codex for Li Botao. On the cubic thermal Wilson lattice with $N$ sites per axis and $V=N^4$ sites, let $Z_{\rm T}$ be the original partition in canonical field normalization, with only the temporal spin seam negative. Write $Z_\sigma$ for the same oriented Pfaffian integral with any of the sixteen periodic or antiperiodic fermion boundary conditions $\sigma$. The gauge law, mass and all scalar normalization factors are held fixed. At $g^2=K/\log N$ take $K>0$, $0<\eta<1$ and the [signed-window parameter](sign.md) $d_0=d_0(4/g^2)$. Uniformly on $m\ge-(1-\eta)d_0$, $|m|\le1/2592$, there are constants $C,c>0$ depending on $K,\eta$ such that for all large $N$,
$$
 \max_\sigma\left|\frac{Z_\sigma}{Z_{\rm T}}-1\right|
       \le C\exp[-c(\log N)^2].                                     \tag{1}
$$
For the physical positive transfer $T_m$ let $\Pi_-$ be the orthogonal projector onto odd Fock parity in the gauge-invariant Hilbert space. Using the original spin closure gives
$$
 0\le\frac{\operatorname{Tr}(\Pi_-T_m^N)}{\operatorname{Tr}T_m^N}
       =\tfrac12\left(1-\frac{Z_{\rm periodic}}{Z_{\rm T}}\right)
       \le C\exp[-c(\log N)^2].                                      \tag{2}
$$
Here $Z_{\rm periodic}$ has periodic fermions in all four directions. At bare mass zero the same left-hand side tends to $1/2$ when $g\downarrow0$ first on each fixed torus. It also tends to $1/2$ on the explicit very weak simultaneous Ward sequence, including its nonzero fitted mass.

**One common unnormalized approximation.** The [local positive density (3)](local_gauge_law.md) uses the product $J$ of the Neumann cube gap indicators and the trace of the real polynomial $P_n(D_W^\dagger D_W)$, where $h=m+d_0>0$, $M=9$ and $n=\lceil(M/h)(\log N)^2\rceil$. For all spin choices the box restrictions of $H_0$ on the same cube are unitarily equivalent by site signs, including any cube crossing a seam. Each translated cube is contractible since its side $L$ is less than $N/2$ for large $N$. The one-link interpolation and five private-edge estimates for the absolute vacuum carry over verbatim: the seam is a fixed spin sign on both orientations and does not affect the polynomial degree or any of the plaquette tests. The exceptional-mass estimate is homogeneous and can be applied before dividing by the absolute vacuum. In particular the same $J$ works for every spin choice.

For large $N$, $n\le C_{K,\eta}(1+\log N)^3$ and $2n<N$. Each closed hop word in the trace of $P_n(D_W^\dagger D_W)$ has length at most $2n$ and has zero winding in every axis. The products of seam signs along it are identical for all spin choices. The entire unnormalized local density, including $J$, its Haar prior, and the scalar in the polynomial, is therefore the same pointwise. Write $Z_{\rm loc}>0$ for its single partition. Its positivity can be read directly using the known thermal vacuum and its good-set bound; since $J$ is common this establishes a positive good set for every other spin choice as well. On this set all oriented Pfaffians are positive by accretivity along the mass interpolation to positive mass.

For every spin choice the [unnormalized comparison](local_gauge_law.md) gives, with $q=(M-h)/(M+h)$ and $\varepsilon=V2^{-2L^4}$,
$$
 \left|\frac{Z_{\rm loc}}{Z_\sigma}-1\right|
 \le (e^{D_n}-1)\left(1+\frac{\varepsilon}{1-2\varepsilon}\right)
             +\frac{\varepsilon}{1-2\varepsilon},\qquad
 D_n=\frac{6Vq^{n+1}}{(n+1)(1-q)} .
$$
Indeed at most $\varepsilon$ of the absolute vacuum is bad for each choice, so $Z_\sigma$ is positive. Good-set polynomial comparison and subtraction of the bad signed vacuum then give the displayed inequality before comparing any spin ratios. Since $q\le e^{-2h/M}$, $1/(1-q)\le M/h$, and $L^4\ge c_K(\log N)^2$, its right side is at most $C\exp[-c(\log N)^2]$. Division through the common $Z_{\rm loc}$ proves (1).

**Thermal parity.** In the original coherent Fock trace the change from temporal antiperiodic to periodic inserts $(-1)^{\widehat N}$, where $\widehat N$ is the canonical occupation operator. The physical gauge projector, spatial kernel and the even pair-creation and pair-annihilation terms all commute with this involution. The conversion between hopping and canonical field normalization is the same for both seams. This is the [spatial transfer argument](static_spatial_transfer.md) applied with the original time axis. The two spectral projections of the involution split the trace into positive even and odd contributions, giving (2). For example the same spatial transfer comparison gives $0\le Z_{\rm static}/Z_{T}\le 3^q[1+C\exp(-c(\log N)^2)]$ uniformly in the number $q$ and positions of static adjoints, using its hopping-normalized convention in both terms.

For two bounded odd operators $O_1,O_2$ on the physical space separated by $0<t<N$ transfer steps, split the trace by fermion parity. Put $p_-=\operatorname{Tr}(\Pi_-T_m^N)/\operatorname{Tr}T_m^N$, $p_+=1-p_-$. Schatten Hölder on the two time segments of exponents $N/t,N/(N-t)$ gives
$$
 \frac{|\operatorname{Tr}(O_1 T_m^t O_2 T_m^{N-t})|}{\operatorname{Tr}T_m^N}
 \le \|O_1\|\|O_2\|
 [p_-^{t/N}p_+^{1-t/N}+p_+^{t/N}p_-^{1-t/N}].
$$
This includes arbitrary odd bounded transfer operators, with no fixed bound on their fermion degree. At a positive time fraction separated from both endpoints, even polynomial growth of their norms in $N$ leaves a superpolynomial decay. The earlier [separated original-row estimate](separated_odd.md) also permits unrestricted bounded gauge spectators and supplies a spatial propagation estimate.

**A different limit on the same observable.** At fixed $N$ and $m=0$, the original [center integration](../mass_root/thermal_center_limit.md) gives $Z_{\rm periodic}/Z_{\rm T}\to0$: the numerator's finite polynomial vanishes on all sixteen centers because its periodic adjoint spinors have constant zero modes; the thermal denominator tends to its strictly positive free value after division by the same pure gauge partition. For $|m|\le M_1/N^4$ on $0<g\le\exp[-\exp(N^5)]$ the [uniform polynomial comparison](../mass_root/simultaneous_free_hierarchy.md) gives the signed ratio up to $\exp(CV\log N)/\log(1/g)$ from the free periodic Pfaffian divided by the free thermal Pfaffian. It uses only the *thermal* lower bound in its denominator and the same link-Lipschitz estimate for the periodic numerator, so it remains valid at a periodic zero. The free ratio is a product over spatial momenta of $\tanh^6(NE_f/2)$, where $E_f$ is the [Wilson time energy](../mass_root/separated_ward_refinement.md). The ordinary and half-shifted temporal products of $2(\cosh E_f-\cos k_0)$ have ratio $(\cosh NE_f-1)/(\cosh NE_f+1)$, and the three adjoint colors supply the cube. At spatial momentum zero, $E_f=|\log(1+m)|$. Every other factor lies in $[0,1]$. The zero mode thus bounds the free ratio by $C_{M_1}N^{-18}$. Equation (2)'s exact parity identity then gives the asserted limit $1/2$. These two different limits use the very same original odd-sector weight. Equation (1)'s mass interval does not contain the known first-block scalar shift or a verified physically tuned soft mass.
