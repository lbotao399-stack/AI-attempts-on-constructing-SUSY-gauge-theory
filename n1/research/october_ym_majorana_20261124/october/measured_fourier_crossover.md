# The three measured Wilson modes at finite side and regulator

Fix a simple gauge group $G$ with adjoint Casimir $C_A$ in the October normalization. On a side $n$ torus take any path whose action in the source link chart has the same derivatives through order four at zero as the Wilson energy. At regulator $\mu>0$, let $P$ be its regulated stationary determinant and $b$ the transverse color. The exact finite measurement with $h=2\pi/n$ is
$$
\operatorname{Re}\frac{\mathrm{transverseMode}(P,b,2)-
  2\mathrm{transverseMode}(P,b,1)+\mathrm{transverseMode}(P,b,0)}{h^2}.
$$
Denote this real number by $M_{n,\mu}$. The source's finite Fourier identity represents it by the forward second difference of the bare traced kernels at external momentum $t e_0$. Their respective weights for vector bubble, ghost bubble, vector tadpole and ghost tadpole are $-1/4,1/2,1/4,-1/2$, including the mode normalization. The Wilson action used below is the fixed one supplied by that identity for every such path. [Exact mode identity](OctoberSecondOrderSlope.lean) · [Matching the four path derivatives](OctoberRegulatedGrid.lean)

Let $d(t)=2-2\cos t$ be the Wilson symbol at $t e_0$. For either vector-bubble routing with a zero internal propagator momentum, division by the propagator denominator of the other leg gives
$$
A_\mu(t)=\frac{C_A d(t)(8-3d(t)/4)}
 {d(t)+\mu^{20}(d(t)+\mu^2)^{-9}} .
$$
The two exceptional grid centers at $t\in\{h,2h\}$ are $k=0,-t e_0$ and give equal traces $A_\mu(t)/\mu^2$. At $t=0$ the zero-center bubble trace itself vanishes. The vector-tadpole term at $k=0$ is the unregulated arch times $\mu^{-2}$ plus a term independent of $t$. Write $d_h$ for one quarter of its unregulated traced arch's real second difference divided by $h^2$. The ordered plaquette variation gives $d_h=C_A[\cos(2h)-2\cos h+1]/(2h^2)$, so $|d_h|$ is bounded uniformly. Both ghost zero-center differences vanish. [Exceptional Wilson vertices](axial_resonant_vertex.md) · [Zero-center arch](axial_zero_tadpole_review.md) · [Independent calculation and exact matrix replay](exceptional_wilson_vertices.md)

Put $\rho=\max(\mu,h)$. There is a constant $K$ independent of $n,\mu,b$ and of the matched path such that, for $h,\mu\le1/16$,
$$
\left| M_{n,\mu}+\frac{11C_A}{24\pi^2}\log(1/\rho)
 -\frac{2A_\mu(h)-A_\mu(2h)}{2n^4\mu^2 h^2}
 -\frac{d_h}{n^4\mu^2}\right|\le K .
$$

**Comparison away from the exceptional centers.** For each internal $k$ put $r=|k|$ in the centered momentum cube and $s^2=\mathrm{stone}(k)+\mu^2$. Thus $2r/\pi\le s$, $s\ge\mu$, $s\le r+\mu$ and $s^2\le17$. At a shifted momentum $q=k\pm t e_0$ write $s_q^2=\mathrm{stone}(q)+\mu^2$. For $0\le t\le2h$, one has $|s_q-s|\le2h$. If $r>8\rho$, then $2h/s\le\pi/8<1/2$. If $\mu\ge h$, each of $s,s_q$ is at least $h$, so $1/3\le s_q/s\le3$. On either region all three squared scales $s^2,s_{k+t e_0}^2,s_{k-t e_0}^2$ have uniformly bounded ratios.

For the symbol at $q$, use $a=\mu^2/s^2$, $v=s_q^2/s^2$. Its regulated denominator divided by $s^2$ is $v-a+a^{10}v^{-9}$. This is strictly positive on the compact domain $0\le a\le1$, $a\le v$, $1/9\le v\le9$. For $1\le j\le3$, $s^j|\partial_t^j v|$ is bounded. Indeed the derivatives of $s_q^2$ are $\pm2\sin(q_0),2\cos(q_0),\mp2\sin(q_0)$ and $|\sin q_0|\le s_q$. Repeated differentiation gives the following bounds for order $j=0,1,2,3$, where each row is the absolute size or the matrix norm after multiplication by $s^j$. [Original inverse and ordered insertions](wilson_regulator_pole_reconstruction.md)

| Factor | Bound after differentiation |
|---|---|
| Either scalar inverse propagator | $C s^{-2}$ |
| One-leg vertex, at either routing | $C s$ |
| Two-leg vertex | $C$ |

For the second row, the fixed unregulated one-leg vertex vanishes at zero momenta and has bounded derivatives on the compact real ranges. Its value is bounded by $C(r+|t|)\le C's$. The regulator part is the unregulated scalar one-leg vertex times a sum of terms $\mu^{20}(s^2)^{-i}(s_q^2)^{-(10-i)}$ with $1\le i\le9$. Each of these terms and its scaled derivatives are bounded by compactness of $(a,v)$. For the third row, an ordered pair of single insertions has coefficient $\mu^{20}(s^2)^{-i}(s_q^2)^{-j}(s^2)^{-l}$ with $i+j+l=11$ and positive indices. Its scaled derivatives cost at most $C s^{-2}$, which the two one-leg factors absorb. The direct two-leg insertions and their derivatives are bounded on this same compact real range. Taking the trace of the ordered bubble and tadpole products now gives $|\partial_t^j F(t,k)|\le C s^{-2-j}$ for each channel trace $F$.

For $r>8\rho$ the forward second difference differs from the second derivative by at most $C h r^{-5}$, by integrating the third derivative in $h^{-2}\int_0^h\int_0^h F''(u+v,k)\,du\,dv$. Each dyadic shell $R<r\le2R$, $R\ge8\rho$, has at most $(5R/h)^4$ centers. The error in the normalized grid sum is bounded by a fixed multiple of $h/\rho$. The [nonzero-grid calculation](bare_fourier_crossover.md) therefore supplies the full logarithm outside this ball: enlarging its inner radius from $2\rho$ to $8\rho$ costs a constant by the full-cube bound at nonzero grid centers.

If $\mu\ge h$, the bound for $j=2$ controls each second difference inside $r\le8\rho$ by $C\mu^{-4}$. There are at most $(1+16\mu/h)^4$ centers. Their normalized total is bounded. The expressly isolated bubble term is also bounded since $0\le A_\mu(t)\le8C_A$ for the two stated $t$, and $1/(n^4\mu^2h^2)\le (2\pi)^{-4}$. The isolated arch costs at most a constant as well.

Suppose $\mu<h$. There are at most $17^4$ inner centers. For $t=0,h,2h$, every nonzero grid momentum among $k,k\pm t e_0$ has Wilson length $\sqrt{\mathrm{stone}}\ge2h/\pi$. Each such inner nonzero length is at most $10h$. When the required denominators are all nonzero in this sense, the ratio $s_q^2/s^2$ is in $[4/(101\pi^2),101\pi^2/4]$. The same positive denominator on this enlarged compact interval gives the undifferentiated bounds in the table at scale $h$ and give $|F(t,k)|\le C h^{-2}$. After the second difference and grid weight these centers cost a constant. For a bubble only $k,k+t e_0$ enter. For a tadpole, if $k\pm t e_0=0$ while $k\ne0$, both ordered terms with single insertions have the exact factor $\sin^2 k_1=0$. The surviving direct arch with inverse at $k$ costs at most $C h^{-2}$. At $k=0$ the remaining direct vector arch has the stated second difference. Thus the only terms requiring separate extraction are precisely the displayed two bubble routings and the direct arch at zero. [Scalar two-insertion trace](OctoberBareRegulatorTadpoleTrace.lean) · [Four identical vector regulator copies](OctoberBareVectorRegulator.lean)

**The limiting coefficient.** Take $n\to\infty$, $\mu\downarrow0$ and $L=\log(1/\mu)$. The coefficient measured by the three original modes obeys
$$
\frac{M_{n,\mu}}{L}\longrightarrow-\frac{11C_A}{24\pi^2}
\quad\Longleftrightarrow\quad (n\mu)^2 L\longrightarrow\infty .
$$
Indeed, write $y=(n\mu)^{-2}/L$. When $y$ is bounded by $D>0$,
$$
0\le L-\log(1/\rho)\le\max\{0,\log(2\pi)+\tfrac12\log(DL)\}.
$$
The normalized exceptional terms equal
$$
\left(\frac{2A_\mu(h)-A_\mu(2h)}{8\pi^2}+\frac{d_h}{n^2}\right)y .
$$
For $y\to0$ these terms tend to zero. On any subsequence with $y$ bounded below away from zero, $n\mu\to0$. There $d(jh)/(jh)^2\to1$ and $\mu^2/d(jh)\to0$ for $j=1,2$, giving $A_\mu(h),A_\mu(2h)\to8C_A$. The prefactor tends to $C_A/\pi^2>0$. Thus if $y\to y_0<\infty$, the measured limit is $-11C_A/(24\pi^2)+C_A y_0/\pi^2$. If $y\to\infty$ the normalized measurement tends to $+\infty$. These subsequence statements prove necessity.
