# Opposite Ward signs at equal action and vanishing plaquette angles

Wilson–Majorana B08.3.3, [Issue 107][issue]. Human operator Li Botao. OpenAI Codex, derivation. Input [7a35643c][input]. The [November calibration of marked histories][qcd] and [same-partition reading][chiral] are applied to the two original independent Ward histories. The two gauge fields below have equal Wilson action, small curvature on every plaquette and strictly positive oriented Pfaffians at both $m=-1/2$ and $m=-1/2592$. Their original vacuum-normalized Ward numerators have opposite signs at every admitted cutoff.

## Two periodic fields

Fix $3\mid N$, $N\ge36$, $t=N/3$, $V=N^4$, $\beta=4\log N$, and set $\theta=2\pi/N^2$. All links are diagonal in the same Cartan frame. A fundamental unit flux in the $(i,j)$ plane has link angles $\theta x_i$ in direction $j$ and $-N\theta x_j\mathbf1_{x_i=N-1}$ in direction $i$, for the link parametrization $\exp(i\sigma_3\,\mathrm{angle})$. Its plaquette angles are $\theta$ modulo $2\pi$ even at the periodic corner. Both fields carry this flux in the magnetic plane $(1,2)$. Give each the constant fundamental direction-three angle $\pi/(4N)$.

The first field also has unit electric flux in plane $(0,1)$. For the second field write $k=\lfloor N/36\rfloor$. Its electric plaquette angles are $u$ on the $6k$ time bonds $[-3k,3k-1]$, $-3u$ on the $2k$ bonds $[t-k,t+k-1]$, and zero elsewhere, cyclically. Their sum vanishes. A periodic direction-one link with those temporal increments realizes the field. Choose $u$ by
$$
 6k(1-\cos u)+2k(1-\cos 3u)=N(1-\cos\theta),\qquad \theta<u<2\theta .
$$
At $u=\theta$ the left side is at most $24k(1-\cos\theta)$. At $u=2\theta$ it is at least $(81/100)96k\theta^2/2>N\theta^2/2$, using $\sin v\ge9v/10$ for $0\le v\le1/2$ and $N<72k$. Strict increase throughout gives a unique solution. For both fields the sum $E$ of the original plaquette defects satisfies
$$
 E=2V(1-\cos\theta)<4\pi^2 .
$$
Every plaquette angle has absolute value at most $6\theta$. The first field minimizes each single-link conditional action, since its incident opposite faces give conjugate phases and a positive real staple relative to that link. Its [conditional excess][tail] $y_e$ is zero. The second satisfies $y_e\le6\beta(1-\cos6\theta)$ on every link since the staple length is at most six. Both satisfy the mean-excess restriction of 144 at every period. For instance the last upper bound is at most $1728\pi^2\log N/N^4<1$ for $N\ge36$.

Each field is independent of direction three. For a charged Fourier mode with $q_3=2\pi j/N\pm\pi/(2N)$, multiplication of the Wilson operator by $\gamma_3$ gives a Hermitian operator plus $i\sin q_3$ times identity. The covariant Wilson differences are Hermitian, the covariant centered differences are skew-adjoint, and $\gamma_3$ anticommutes with the three perpendicular gamma matrices. Thus the charged singular values are at least $|\sin q_3|\ge\sin(\pi/(2N))$, independently of the real mass. The neutral block is the free gluino. Its antiperiodic temporal frequency has either nonzero sine or frequency $\pi$ with real part at least $2+m$. Hence for $m>-1$ there is no zero. Continuation from positive mass fixes the positive Pfaffian orientation.

## Complete Ward readings on each orbit

Average each history over translations independently, keeping the original thermal seam. Write $a=1+m$, $f=a^{t-1}/(1+a^N)$ and $b=a^{N-t-1}/(1+a^N)$. Every clover selects neutral colour; the full spatial sum selects its zero spatial momentum. The propagator is $b(I+\gamma_0)/2-f(I-\gamma_0)/2$, by the geometric series of the two opposite temporal Wilson shifts. The centered slopes of $f,b$ are $\kappa f,-\kappa b$ with $\kappa=(a-a^{-1})/2$.

The amplitude of the constant magnetic clover in the original colour normalization has magnitude $B=2\sin\theta$. Denote the translation-averaged product of the electric clovers at the probe and sink by $X$. It has the same value at all three lags $t,t-1,t+1$:
$$
 X=B^2\quad\text{on the uniform field},\qquad
 X=-\frac{2k}{N}(2\sin u)(2\sin3u)\quad\text{on the pulse field}.
$$
In the four-leaf clover the two adjacent temporal plaquette sines have equal weight. The broad clover's full plateau is $[-3k+1,3k-1]$. At all three lags the entire narrow support translates back inside this plateau, since $[-k-1,k+1]$ is contained in it. The two half-weight endpoints of the narrow pulse give total width $2k$. There are no other overlaps since $t\ge12k$.

Use $c_i,\tau_i,s_i$ for the two original spin readouts of the full clover, centered mixing current and centered supercurrent, respectively, here in the vacuum units of the particular orbit. With $S=b(I+\gamma_0)/2-f(I-\gamma_0)/2$ the spin propagator, $M$ a sink matrix and $H$ the probe bivector, the two undivided-by-spin traces are $-\operatorname{tr}(MSH)$ and $-\operatorname{tr}(\gamma_0MSH)$. Indeed $C^{-1}H^T C=-H$ for the native charge matrix $C$. Insert the original $01$ electric and $12$ magnetic bivectors. The mixed traces vanish. Direct contraction and the centered differences yield
$$
\begin{aligned}
 c_1&=2(B^2+X)(b-f),& c_2&=2(B^2-X)(b+f),\\
 \tau_1&=2\kappa X(b-f),&\tau_2&=-2\kappa X(b+f),\\
 s_1&=2\kappa(B^2+X)(f-b),&s_2&=-2\kappa(B^2-X)(b+f).
\end{aligned}
$$
Multiplication occurs **after** averaging each row in its own history. In the square of the respective orbit vacuum units, the original [numerator and denominator][original] are exactly
$$
 s_2\tau_1-s_1\tau_2=8\kappa^2 X B^2(f^2-b^2),\qquad
 c_1\tau_2-c_2\tau_1=8\kappa X B^2(f^2-b^2).                         \tag{1}
$$
At either negative mass $f>b>0$ and $\kappa<0$. On the uniform field the numerator is positive and the denominator negative; on the pulse field the signs reverse. Their quotient is $\kappa$ on both. In particular a correct negative value of this quotient on a history does not select the desired sign of its numerator.

The magnitude of the pulse numerator divided by that of the uniform numerator in (1) lies strictly between $2499/10000$ and $1/4$ and tends to $1/4$. Indeed let $v=\sin^2(u/2)$ and $T=\sin^2(\theta/2)$, so $0<T<v<1/40000$. Equal action gives $NT=2kv[3+(3-4v)^2]$. The ratio therefore is
$$
 \frac{(1-v)[3-16v(1-v)]}{(1-T)[3+(3-4v)^2]}.
$$
Four times the numerator minus the denominator equals $-52v+112v^2-64v^3+T(12-24v+16v^2)<0$. The ratio is at least $(12-76v)/48>2499/10000$. These are comparisons in each orbit's own vacuum units. At any fixed $-1<m<0$ the two magnitudes are bounded above and below by positive mass-dependent constants times $N^{-8}a^{2t}$ for sufficiently large $N$.

The two **unaveraged vacuum factors** at the specified nonexceptional direction-three toron can also be compared. Interpolate the periodic electric link angles linearly at fixed magnetic field and fixed direction-three toron. Use a temporal primitive of the pulse in $[0,6ku]$. The direction-one angles differ by at most $9/N$ since the uniform angle is at most $2\pi/N$ and $6ku<2\pi/(3N)$. The compensating direction-zero angles differ by at most $2\pi$ and occur on just one time slice. In one charged direction-three Fourier block, of dimension $4N^3$, the trace norm of the derivative of the Wilson matrix along this path is at most $(72+32\pi)N^2$. Indeed each changed link per transverse block has two hops with rank-two spin projectors and charged phase derivative at most twice the fundamental angle change. The bulk has $N^3$ such links and the compensating slice has $N^2$. By the charged gap just proved, the absolute derivative of the log determinant magnitude in that block is at most $(72+32\pi)N^2/|\sin q_3|$. Each odd integer distance of $4j\pm1$ from $2N\mathbb Z$ occurs at most twice in either grid. Hence the sum of $1/|\sin q_3|$ in either charge is at most $2N(1+\log N)$ by the sine chord inequality. The Majorana logarithm has half the sum of the two charged logarithms; the neutral block cancels. In total
$$
 \left|\log\frac{\operatorname{Pf}_{\rm pulse}}{\operatorname{Pf}_{\rm uniform}}\right|
 \le 2(72+32\pi)N^3(1+\log N).
$$
Thus the ratio of the magnitudes of the raw orbit numerators, including both Pfaffians and the equal Wilson weights, has logarithm divided by $V$ tending to zero. The sharper ratio $1/4$ above requires division by each orbit's own vacuum squared.

## Integration over the center lifts and four Cartan holonomies

All face half-traces on the representatives exceed $15/16$. Multiply every fundamental link by an independent center sign and integrate the signs with their original conditional Wilson probabilities. The Pfaffian and its orientation depend only on the adjoint links. In the [center orbit estimate][center] the probability of any negative face sign is at most $66N^{-21}$: the map from link signs to face signs has equal fibers, and any nonempty defect set has at least six faces. The relative weight of a negative face is at most $N^{-8(15/16)}$. This bound holds for either representative and every added constant Cartan holonomy.

For every lift the nonzero clover components still lie in the original two planes and neutral colour, with magnitudes at most $B$ and $6B$. The complete neutral inverse between slices at each of the three lags has spatial operator norm at most $6a^{t-1}$ at the two negative masses. To see this, in the [free thermal pole formula][pole] use $A=a+\sum_{i\,\mathrm{spatial}}(1-\cos k_i)\ge1/2$. The pole energy obeys $E_{\rm f}\ge-\log a$ since $a+2-1/a\ge1/2$ on $1/2\le a\le1$. Both $|A-\cosh E_{\rm f}|$ and the Euclidean norm of the spatial sines are at most $\sinh E_{\rm f}$. Each pole numerator therefore costs at most $3\sinh E_{\rm f}$, with denominator $2A\sinh E_{\rm f}(1+e^{-NE_{\rm f}})$. Both arc lengths are at least $t-1$.

Spatial origin averaging writes each full source pairing with $N^{-3/2}$ times the constant spatial vector on each side. Each endpoint acts by multiplication by a spin matrix of norm at most $7B$. The four-spin trace and centered differences therefore bound every $s_i,\tau_i,c_i$ in absolute value by $1200 B^2 a^{t-1}$, including all spatial modes on the bad lifts. Compared with the all-positive-face rows, each centered mean changes by at most twice this bound times the bad probability. A two-by-two determinant consequently changes by at most
$$
 8\cdot1200^2\cdot66N^{-21} B^4 a^{2t-2}.
$$
At both negative masses $|\kappa|\ge1-a\ge1/2592$, $|\kappa|\le3/4$ and $(1-a^{2t})/(1+a^N)^2\ge(1-a)/4$. For either orbit the smaller absolute value of the two determinants in (1) thus exceeds $[8\cdot2499/(4\cdot10000\cdot2592^3)]B^4 a^{2t-2}$. Even at $N=36$ the relative perturbation of either determinant is below $10^{-13}$.

Averaging over all four Cartan holonomies preserves this conclusion. They change the charged vacuum; it is positive whenever both charged direction-three grids miss $\pi\mathbb Z$, and nonnegative at exceptional angles by continuity. The integral of the vacuum is positive. The neutral contraction is independent of these angles and multiplies this same vacuum by exact colour factorization, including at its zeros. The full center average has the stated relative error in its own signed vacuum units. If the lifts are further conditioned on the [mean-excess restriction][tail], all flat-center lifts are retained, so the conditional bad probability can only decrease. The exact action match applies to the representatives, their Cartan shifts and flat-center lifts.

The subextensive comparison of the two raw numerator magnitudes also holds after **all four toron averages and the center sums**. Put the total adjoint direction-three angle $\eta$ on one seam by a Cartan gauge transformation; this leaves all perpendicular Cartan links unchanged. As a function of $\eta$ the nonnegative Pfaffian has trigonometric degree at most $D=2N^3$. Only $N^3$ seam bonds vary and each [bond polynomial][bond] has degree at most two in the adjoint rotation. For $\eta\in I=[\pi/3,2\pi/3]$ every charged momentum $(2\pi j\pm\eta)/N$ has distance at least $\pi/(3N)$ from $\pi\mathbb Z$ for either parity of $N$. In each successive distance interval of width $\pi/N$ there are at most four momenta of either one charge. The sine chord bound therefore gives a sum of reciprocals at most $8N(1+\log N)$ per charge. The preceding trace-norm proof holds throughout $I$ with 8 in place of 2 in its final bound, uniformly in the other three angles.

For completeness let $h$ be either nonnegative Pfaffian as a function of $\eta$, $d=2D$, and $L=\pi/3$ the length of $I$. The ordinary polynomial $z^Dh(\eta)$ in $z=e^{i\eta}$ has degree at most $d$. Divide $I$ into $2(d+1)$ equal bins and choose a point in each alternate bin with $h\le 2(d+1)\int_I h/L$. For the resulting points $z_j$ the chord bound gives $|z_j-z_k|\ge |j-k|L/[\pi(d+1)]$. The Lagrange numerators are at most $2^d$ on the unit circle and the reciprocal denominator products sum to at most $[\pi(d+1)/L]^d 2^d/d!$. Using $d!\ge(d/e)^d$ yields
$$
 \int_0^{2\pi}h\,d\eta
 \le \frac{4\pi(d+1)}{L}(24e)^d\int_I h\,d\eta .
$$
Apply this to the pulse vacuum, compare pointwise to the uniform vacuum on $I$, then integrate the other three angles. Reversing the roles gives the reverse comparison. The logarithm of the interpolation factor grows at most as a constant times $N^3$. Since the all-positive-face center weights match by equal action and equal fiber size, the two center partition factors differ by a ratio in $[1-66N^{-21},(1-66N^{-21})^{-1}]$. The same bounds apply with the mean-excess cut. The relative control of both signed-normalized determinants above and the squared vacuum comparison now give
$$
 \lim_{\substack{N\to\infty\\3\mid N}}
 \frac{1}{N^4}\log\frac{|P_{\rm pulse,\,center+torons}|}
                           {|P_{\rm uniform,\,center+torons}|}=0
$$
in the original undivided units, at each of the two negative masses. This compares the specified orbit measures; their transverse Haar neighborhoods carry additional measure factors.

At either fixed negative mass, the [local logarithm estimate](ward_flux_vacuum_matching.md) further gives a raw signed numerator ratio tending to $-1/4$ after the full toron and center integrations.

The same signs occur in restricted original Haar integrals. At fixed period take small neighborhoods of the gauge and translation orbits of the two representatives with the indicated nonsingular toron. The vacuum is strictly positive there. Gauge and translation averaging of each row is continuous and approaches its respective orbit value uniformly as the neighborhoods shrink. Invariant product-metric tubes have positive Haar measure. The normalized determinants thus retain their respective strict signs on sufficiently small tubes, with two independent integrations. The unrestricted measure still requires control of their weights and of the other fields.

Distinct internal OpenAI Codex reviewer `scope_review` checked the charged gap, the original spin-trace normalization, the periodic source overlaps and the relative center-average bound, and derived both the limiting ratio from equal action and the trace-norm comparison of the unaveraged vacua. [Exact replay](check_ward_flux_orientation.py) checks the original Clifford traces, the finite temporal sums in both parities, the periodic corner links and the rational bounds.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/7a35643c59b3eb7286d2743e480b9c0965303bd9
[qcd]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Target/Calibration.lean#L167-L171
[chiral]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/Marked/Journey/Roll.lean#L70-L77
[original]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f8a66b7bac4860f046683220c4a23f2fb3bf5db2/n1/research/cliff40_20261126/15/b08_numerator_conditioning/mass/sources/original_condition.md#2-the-condition
[center]: cartan_holonomy_ward.md
[tail]: marked_staple_concentration.md
[bond]: finite_wilson_link_cubature.md
[pole]: finite_thermal_negative_ward.md
