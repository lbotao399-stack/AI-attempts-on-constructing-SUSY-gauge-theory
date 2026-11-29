# Complete translation orbits and both orientations of a Ward zero

OpenAI Codex, independent scientific review for issue 149, 29 November 2026. Use the original numerator $P=s_2\tau_1-s_1\tau_2$ and determinant $\widehat\delta=c_1\tau_2-c_2\tau_1$, with the two factors averaged independently over histories before multiplication.

In the numerical and analytic formulas below $P$ and $\widehat\delta$ label products of the normalized one-history rows. In the original [raw-moment convention](../../b08_actual_tuning_20261128/tuning/sources/full_ward_numerator_calibration.md) these quantities are $P/Z_N^2$ and $\widehat\delta/Z_N^2$, with $Z_N$ the relevant one-history normalizer. All derivative bounds for a product use this normalization. Their common factor cancels from the mass ratio.

### Eight-sweep numerical orbits

At $N=36$, seed 16000320, the degree-six return covers all 36 temporal origins of the field with untranslated SHA-256 `3b442a6acc75fe6fa95a206c67e683ca883ae673372d924cff67467979a6ee98`. Each original row already averages the source over the spatial origins and sums its sink. I verified every record CRC, the common field digest and the exact origin set. I averaged the dyadic coefficient endpoints degree by degree, averaged the individual residual and derivative error bounds, and applied interval Horner and its differentiated polynomial on the 32 cells $[-1+i/16,-1+(i+1)/16]$ in $x=2592m$. The [mass-curve residual formulas](../physical_period/replay_mass_curve.py) give

$$
-916<10^{18}P<-890,\qquad
-2601<10^{18}\widehat\delta<-2573,\qquad
-53/10<10^{18}\partial_x P<-9/10 .
$$

The complete translation average has a fixed sign throughout the cap. The four-origin crossing on the same field uses a different distribution of origins. This complete-orbit result also excludes any proof requiring an orbitwise Ward numerator zero for every fine input at this period. The cluster return `science29-exact-phase4.xz` has SHA-256 `b299915bd2ffea1c7efc30ec3d36f9ef1c8795569c33cc28385cf0b424022dd8`.

For the eight-sweep cold and hot complete orbits at each of $N=36,39$, let $r$ be their effective positive hot-to-cold odds. Write the unnormalized numerator as $P_{\rm cc}+r(P_{\rm ch}+P_{\rm hc})+r^2P_{\rm hh}$, with letters denoting the two ordered independent draws. Both physical masses $m=\pm1/2592$ give negative constant and positive quadratic coefficient, hence exactly one positive odds root. The table gives outward integer bounds for the normalized numerator in units of $10^{-18}$. They follow by substituting the displayed rational odds in the [endpoint replay](../physical_period/replay_orbits.py) of the complete 150-pair eight-sweep return.

| $N$ | $x$ | Left odds | Numerator at left | Right odds | Numerator at right |
|---:|---:|---:|---:|---:|---:|
| 36 | $-1$ | $2/3$ | $[-68,-29]$ | $71/100$ | $[19,59]$ |
| 36 | $1$ | $2/3$ | $[-52,-25]$ | $71/100$ | $[35,63]$ |
| 39 | $-1$ | $23/20$ | $[-239,-38]$ | $5/4$ | $[9,203]$ |
| 39 | $1$ | $23/20$ | $[-219,-80]$ | $5/4$ | $[24,159]$ |

Throughout the respective closed odds intervals, $10^{18}\widehat\delta<-2000$ at period 36 and $10^{18}\widehat\delta>4500$ at period 39. In fact the upper bound on the period-36 unnormalized determinant is $-2570-7434(2/3)+2899(71/100)^2<-2000(1+71/100)^2$. The lower bound at period 39 is $85629-51512(5/4)+2219(23/20)^2>4500(1+5/4)^2$.

The subsequent cluster return `science29-exact-phase5.xz`, SHA-256 `abc3f68a71daf9a4db9507b632d6dea64cf0db06e7fee878a05901e17151969d`, completes **both** period-36 orbits. I repeated the coefficient-average replay on all 72 degree-six records. On the whole cap the hot-only numerator lies in $(6400,6512)10^{-18}$, while the cold one is negative. At fixed $r=2/3$ the normalized numerator is below $-24\cdot10^{-18}$, and at $r=71/100$ it exceeds $24\cdot10^{-18}$. Throughout this odds strip $10^{18}\widehat\delta<-2076$. For this last bound enclose the three determinant coefficients separately on each mass cell and bound the denominator by $(1+r)^2$. Each mass has a unique positive odds root $r_*(x)$ in the strip. Its partial numerator derivative in $r$ is strictly positive there because the quadratic has simple roots of opposite signs. Exact endpoint substitution tightens the odds intervals to

$$
68818<10^5r_*(-1)<69291,\qquad
68332<10^5r_*(1)<68804 .
$$

For the mass-independent **effective** ratio $r=6881/10000$, the normalized values and the bounds on all 32 cells are

$$
\begin{aligned}
-9.73&<10^{18}P(-1)<-0.18,&0.13&<10^{18}P(1)<9.63,\\
3.75&<10^{18}\partial_xP<6.09,&-2279&<10^{18}\widehat\delta<-2222 .
\end{aligned}
$$

Hence the complete-orbit mixture has exactly one simple numerator zero and its mass ratio crosses downwards. For fixed positive **bare** odds the effective odds equal those bare odds times $S(x)$, the ratio of the Wilson and oriented vacuum factors of the two fields (hot divided by cold). The ratio $r_*(x)/S(x)$ gives the required bare odds at each mass. All these functions are real analytic on a neighborhood of the cap, by the spatial gap and the simple positive odds root. In particular, if

$$
\frac{S(1)}{S(-1)}\ge\frac{68804}{68818},
$$

then the required bare odds at the left endpoint strictly exceed those at the right. The mean value theorem gives an interior point where their derivative is negative. Fixing the bare odds at their value at that point gives a simple **rising numerator** zero, since its partial derivative with respect to bare odds is positive and implicit differentiation reverses the slope. Conversely $S(1)/S(-1)\le68332/69291$ suffices for a simple **falling numerator** zero for some fixed bare odds. The complete determinant is strictly negative at either root. The empirical trace-probe differences do not certify this four-Pfaffian comparison.

### Two explicit complete orbits with opposite mass-ratio slopes

Take $N=36$, $t=12$ and the original magnetic $12$-plane flux with clover $b=2\sin(2\pi/36^2)$. Keep the temporal links equal to the identity. Multiply the three spatial links by the commuting diagonal phases of the [rotating-field construction](../physical_period/rotating_flux.md). At integer time $s$, set their successive angle increments to

$$
\arcsin[\sin(\omega s)/32],\qquad
\arcsin[\cos(\omega s)/32],\qquad
\theta,\qquad \omega=2\pi k/36,\quad k\in\{7,11\},\quad
\theta\in\{0,\pi/6\}.
$$

The first two sequences close because translating by 18 reverses their signs. The third closes since $36\theta$ is a multiple of $2\pi$. The spatial plaquettes are unchanged. The first two electric clovers are $2\cos(\omega/2)/32$ times the sine and cosine of $\omega(s-1/2)$. The third electric clover is $2\sin\theta$. Hence at **every** original point-source origin their scalar product at time separation $u$ is

$$
h_u=H\cos(\omega u)+4\sin^2\theta,\qquad H=4\cos^2(\omega/2)/32^2 .
$$

All clovers select the neutral adjoint colour. Every projected row is constant on its entire translation and gauge orbit. On every colour the Hermitian part of the temporal Wilson hop in $D_0$ is the free antiperiodic time Laplacian divided by two. The three spatial Wilson contributions are positive semidefinite, so $\operatorname{Re}D_m\ge [1-\cos(\pi/36)+m]I\ge(2/36^2-1/2592)I>0$ on the cap. Continuation in mass to the positive leading coefficient fixes the positive orientation of the Pfaffian.

Mix the two $\theta$-orbits for one fixed $k$. Write $\lambda(m)$ for the effective probability of $\theta=\pi/6$. The dependence of each projected row on the electric scalar products is linear, while the magnetic row is the same on both components. Thus the averaged rows use $h_u=H\cos(\omega u)+\lambda(m)$. With $a=1+m$, put $g=a^{23}/(1+a^{36})$, $f=-a^{11}/(1+a^{36})$ for the two neutral thermal propagators at $t=12$. The [ordered spin traces](../physical_period/check_rotating_flux.py) give

$$
\begin{gathered}
A=(h_{13}/a-ah_{11})/2,\qquad B=(ah_{13}-h_{11}/a)/2,\qquad L=(a-a^{-1})/2,\\
D_B=8b^2(g^2 A+f^2B),\qquad D_E=8h_{12}gf(A+B),\qquad
P=L D_B,\qquad \widehat\delta=D_B+D_E .
\end{gathered}
$$

The half-difference $(h_{13}-h_{11})/2=-H\sin(2\pi k/3)\sin\omega$ is independent of $\lambda$. Its absolute value exceeds $16/(25\cdot1024)$ because $H>1/1024$, $|\sin(2\pi k/3)|>4/5$ and $\sin\omega>4/5$. Both $A$ and $B$ differ from this half-difference by at most $(1+1/256)/2591$, uniformly for $0\le\lambda\le1$. Subtracting gives $|A|,|B|>1/5000$ with the sign of the half-difference. Also $|g|,|f|>1/4$ and $\max(g/|f|,|f|/g)<2$, using $|\log a|\le1/2591$ or the binomial bounds on $a^{36}$. Consequently $|D_B|>b^2/5000$ on the entire cap for every mixture. Its numerator has precisely one zero, at $m=0$.

For $\lambda=0$, $h_{12}=-H/2<0$ and $D_E$ has the sign of $D_B$. For $\lambda=1$, $h_{12}=1-H/2>0$ and $D_E$ has the opposite sign. Since $A,B$ have the same sign,

$$
|D_B/D_E|\le\frac{b^2}{1-H/2}\max(g/|f|,|f|/g)<1/2\qquad(\lambda=1).
$$

Both pure orbits therefore have $|\widehat\delta|>b^2/5000$ on the whole cap. At $m=0$, $g=-f=1/2$, $A=B=-H\sin(2\pi k/3)\sin\omega$ and $L'=1$. For any mixture with $b^2+H/2\ne\lambda(0)$ this gives the exact slopes

$$
P'(0)=-4b^2H\sin(2\pi k/3)\sin\omega,\qquad
\left(\frac{P}{\widehat\delta}\right)'(0)=\frac{b^2}{b^2+H/2-\lambda(0)} .
$$

The raw numerator falls for $k=7$ and rises for $k=11$. The ratio rises on the $\theta=0$ orbit and falls on the $\theta=\pi/6$ orbit for either $k$. Positive mixtures give ratio slopes exactly $2$ and $-1$ by taking $\lambda(0)=H/2+b^2/2$ and $H/2+2b^2$, respectively. Both numbers lie strictly between zero and one.

Indeed the effective odds $\lambda/(1-\lambda)$ equal the fixed bare odds times the Wilson density ratio times the ratio of the actual two oriented vacuum Pfaffians. Prescribing either value of $\lambda(0)$ therefore takes two positive, mass-independent bare weights. Differentiating the effective log odds gives half the difference of the two traces of $D_m^{-1}$. Equal Pfaffians on translates of one field remove this mass dependence within each orbit. Its derivative cancels from the displayed slopes because $P=L D_B$ and $L(0)=0$. A mass-independent October output likelihood multiplies each bare orbit weight by its own orbit-averaged likelihood. The rows in this construction are equal at every origin. For a common output the same formulas apply with the resulting odds. For a single orbit every positive such observation preserves its complete mass curve.

Two different October outputs can give different effective fractions $\lambda_1,\lambda_2$ for the first history (mass and supercurrent rows) and second history (mixing row). Adding the constant electric scalar product changes the first mass row by $2\lambda_1(g+f,f-g)$ and the mixing row in either history by $2L\lambda_i(g+f,f-g)$. Their collinearity makes the term involving the product of the two orbit indicators vanish in each directed determinant. Even a joint positive likelihood thus gives the same answer from its two marginal fractions. Compute $D_B$ with the second history's fraction, and put $D_E^{(1)}=8gf(A+B)$ for unit electric mass row, also against that second mixing row. Then

$$
P=L\big[D_B+(\lambda_1-\lambda_2)D_E^{(1)}\big],\qquad
\widehat\delta=D_B+(\lambda_1-H/2)D_E^{(1)} .
$$

Indeed $s=-Lc^B-\tau$ on the first history and its mixing row minus the second mixing row is $2L(\lambda_1-\lambda_2)(g+f,f-g)$. At zero mass the ratio slope becomes $[b^2-\lambda_1(0)+\lambda_2(0)]/[b^2+H/2-\lambda_1(0)]$ when the denominator is nonzero. Equality $\lambda_1(0)-\lambda_2(0)=b^2$ is precisely the exceptional condition for a vanishing numerator slope in this family.

Each pure-orbit orientation persists in the original sea conditioned on a sufficiently thin open, translation- and gauge-invariant tube. Indeed compactness of the orbit times the closed mass cap and its strict accretivity margin give uniform convergence of the two-history reduced kernels and their first mass derivatives to the constant orbit values as the tube radius tends to zero. In differentiating any normalized positive tube average add the covariance with half the sum of the two traces of $D_m^{-1}$. This trace remains bounded uniformly on a fixed sufficiently small tube. Subtract the constant orbit value in the covariance, whose absolute value is then bounded by twice the supremum norm of the kernel difference times the trace bound. This proves uniform first-derivative convergence even with an arbitrary fixed mass-independent positive October likelihood of positive tube integral. The denominator stays separated from zero on the cap. Near zero the numerator derivative keeps its strict sign, and outside a fixed interval around zero the numerator is separated from zero by its full-cap bound. The resulting conditioned ratio has exactly one simple root with the prescribed orientation. Each tube has positive product Haar measure.

### A necessary bound on an unrestricted integral

At $m=+1/2592$ the unrestricted Wilson–Majorana probability is positive. Let $p$ be the probability of a translation-invariant neighborhood of the certified cold orbit on which the directed two-history kernel of the separately orbit-averaged rows is below $-8\cdot10^{-16}$ whenever both histories lie there. Such an open neighborhood exists by the strict cold margin and continuity on the compact orbit. Its probability is positive because the gauge density and positive-mass Pfaffian are positive. Translation invariance permits separate orbit averaging in the original physical numerator. A gauge observation that breaks this invariance requires its own conditional rows.

For all fields at this positive mass, $\|D_m^{-1}\|\le2592$. The normalized spatial source column has norm at most $12N^{-3/2}$, the full summed sink at most $12N^{3/2}$, and the three-plane mixing sink at most $6N^{3/2}$. The four spin columns thus bound the absolute directed numerator kernel by $2(576\cdot2592)(288\cdot2592)=2\,229\,025\,112\,064$. If the unrestricted normalized numerator is nonnegative, the positive part outside the two-neighborhood event must integrate to at least $8\cdot10^{-16}p^2$. In particular,

$$
1-p^2\ \ge\ \frac{8\cdot10^{-16}}{2\,229\,025\,112\,064}\,p^2 .
$$

This is a necessary compensation bound. Neither the isolated finite orbit nor the tube existence calculation supplies the physical value of $p$, the balance of the two ordered cross terms, or the unrestricted mass zero.

## Period 42 with 1,000 unrestricted temporal links on the hot component

Reviewed and signed by OpenAI Codex, 29 November 2026. Set $x=2592m\in[-1,1]$ and $r=2^{-76}$. In each independent history restrict the original Wilson–Majorana measure to $C\cup H_{1000}$, the complete cold adjoint tube and the hot tube with 1,000 named nontree temporal adjoint links free. The choice of bonds translates with the hot box. Gauge and translation saturation, all fundamental center lifts, the antiperiodic spinor translation and the positive oriented Pfaffian are retained. The cold tube already contains an open set of positive Haar measure. [Tree-gauge events and hot odds](physical_orbit_odds.md)

The cold 16-sweep record at seed 19290420 has matched digest across all 42 origins and the center-price export. The certified surface mean is $6853627878337717/9007199254740992>3/4+4r$. Matching tree-gauge lifts changes a plaquette half-trace by at most $4r$, so every closed cold defect still has mean price above $3/4$. The [connected-surface count](center_surface_price.md) gives nonflat probability $p<10^{-40}$ with $q=80/42^6$, by $p\le z/(1-z)$ and $z=(6\cdot42^4/80)q^6/(1-q)$. The measured gap gives inverse bound $1024$ at the reference and $2048$ on both tubes. For each spatially averaged row the matched value and its $x$ derivative have perturbation constants bounded by
$$
 4[576(2048+1024)+144\cdot8\cdot2048\cdot1024]<2^{34},\qquad
 \frac4{2592}[576(2048^2+1024^2)+144\cdot8\cdot2048\cdot1024(2048+1024)]<2^{34}.
$$
Each row and derivative is consequently within $E=2^{34}r+2\cdot576\cdot2048p$ of its matched flat representative after center averaging. Translation invariance gives the complete average over the 42 origins, also for the product with the translation-invariant Pfaffian score $S=\operatorname{Re}\operatorname{Tr}D^{-1}/(2\cdot2592)$. On $C$ its departure from the common reference score is at most $6\cdot42^4\cdot8\cdot2048\cdot1024r/2592<2^{37}r$. The additional covariance in differentiating the conditional mean is at most $2E\,2^{37}r$, so the cold row and derivative radii are both below $2^{-41}$. [Matched-clover inequalities](measured_tube.md)

The probability of $H_{1000}\setminus C$ in the union is less than $\exp(251+390000-27\cdot42^4/100)=\exp(-11247673/25)$. On the union the original point row and its $x$ derivative have modulus below $2^{29}$ by $576\cdot2048\cdot42^{3/2}<2^{29}$ and $2048/2592<1$; $|S|<2^{24}$. A hot probability $h$ changes the conditional derivative by at most $2h\,2^{29}(1+3\cdot2^{24})$, by applying the mixture bound to the differentiated row and its score covariance. The same estimate with $4\epsilon$ in place of $2h$ controls a mass-independent prescribed terminal word with relative likelihood discrepancy $\epsilon=2^{-53}42^{-316}$ under the [fitted October class-bit conditions](october_class_bits.md). This last comparison uses the unaveraged point row. The total perturbation of every row and derivative is below $2^{-40}$.

I verified the widened rational enclosures on all 64 closed mass cells and the field identity and gap on all 42 records. For the normalized numerator and determinant and their tuning ratio,
$$
 -348\cdot10^{-17}<P/Z_N^2<-315\cdot10^{-17},\quad
 28\cdot10^{-15}<\widehat\delta/Z_N^2<30\cdot10^{-15},\quad
 -121/1000<P/\widehat\delta<-111/1000,\quad
 10^{-17}<\partial_x(P/Z_N^2)<7\cdot10^{-17}.
$$
If the prescribed terminal words differ between histories, the normalization is the product of their separate conditional partitions. The unrestricted period-42 numerator also receives the contribution of the exterior of this union. [Mass archive and replay](../physical_period/replay_cold42.py)
