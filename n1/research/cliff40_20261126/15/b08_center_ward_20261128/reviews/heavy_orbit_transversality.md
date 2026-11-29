# Large-mass coefficients and a transverse zero at fixed bare weights

Independent scientific review by OpenAI Codex for issue 149. The coordinating author proposed a resultant test on the two measured complete spacetime orbits. This note proves the implication of such a test and specifies the two coefficients it needs.

### First two raw coefficients

Fix $N=36$, $V=N^4$, $t=N/3$, $d=t-1$ and the original Wilson matrix $D_m=zI-B$ with $z=m+4$. The [measured orbit rows](full_orbit.md) use all four source spin columns, the uniform spatial source weight $N^{-3}$, the full spatial sink sum, and the mean over all $N$ time translations. Let $Q$ be the full clover source and $L_S,L_T$ the supercurrent and electric mixing sinks without their centered difference. For each spin projection $\Gamma=I,\gamma_0$ the uncentered readout includes the original minus sign $-\operatorname{Re}\operatorname{tr}(\Gamma L D_m^{-1}Q)$. The earlier slice has centered weight $-1/2$, hence the earlier contraction has net sign **plus** if the trace is implemented without its leading minus.

The vacuum $Z_U^{\rm f}(z)$ of one fixed field is monic of degree $6V$ in $z$. For large positive $z$,

$$
Z_U^{\rm f}(z)=z^{6V}\exp\!\left[-\frac12\sum_{k\ge1}
\frac{\operatorname{Tr}B^k}{kz^k}\right]=z^{6V}[1+O(z^{-4})].
$$

The terms of the sum count hopping lengths. There are no returning walks of length one or three at this period. A two-hop return encounters complementary spin projectors. Multiplying the inverse contraction by this oriented vacuum gives the two-source complementary Pfaffian, a polynomial valid also at singular masses.

The inverse between the source and the earlier slice has first two terms $z^{-d-1}B^d$ and $z^{-d-2}B^{d+1}$ with their indicated slice projections. Define $T$ as the part of $B$ moving an input forward by one unit of time, and $J$ as its full spatial hopping part. The two projected inputs at the earlier slice are exactly

$$
 T^dQ,\qquad \sum_{j=0}^d T^{d-j}JT^j Q .
$$

Here $j$ counts time hops before the unique spatial hop. A length-$d+1$ path with displacement $d$ cannot consist solely of temporal hops, by parity. A temporal winding in the other direction requires at least $N-d>d+1$ hops. The later centered slice at $t+1$ first appears at $z^{-d-3}$. In the [Wilson stencil](../physical_period/ward.cpp) a forward move from $y$ to $y+e_i$ carries $(I+\gamma_i)/2$ and $\operatorname{Ad}U_i(y)^T$; a backward move from $y$ to $y-e_i$ carries $(I-\gamma_i)/2$ and $\operatorname{Ad}U_i(y-e_i)$. The factors act on their respective spin and colour spaces. For an interior spatial hop, $P_+(I\pm\gamma_i)P_+/2=P_+/2$ with $P_+=(I+\gamma_0)/2$. At the two endpoints the full ordered two-projector products are required. Both spatial signs and all three axes contribute.

Equivalently propagate the marked and unmarked columns from $(Q,JQ)$ by $(X,Y)\mapsto(TX,TY+JTX)$ for $d$ steps. On a $12\times3^3$ auxiliary torus I compared both columns against the full eight-hop stencil using exact dyadic spin projectors, noncommuting signed-permutation colour transports and arbitrary Gaussian-integer sources. All four displacements $d=1,2,3,4$ agreed entry by entry.

For the orbit average the spin seam is fixed relative to the translated source. The forward $d$-hop line from time zero has no minus sign. A bulk calculation with unshifted periodic gauge links uses the same relative convention for origins in the last $d$ time slices. If it uses a fixed antiperiodic matrix across the absolute seam, its endpoint contraction needs the compensating wrap sign for those origins.

For field $U$, denote the resulting two coefficients of the centered supercurrent vector by $S_{U,0},S_{U,1}$ and of the mixing vector by $T_{U,0},T_{U,1}$, each with components for $I,\gamma_0$. They include the contraction and the spacetime average just specified. For either raw vector the factors multiplying these coefficients are $z^{6V-t}$ and $z^{6V-t-1}$. For example the straight temporal contractions at length $d$ yield

$$
S_{U,0}=(-B_U(d)-E_U(d),-B_U(d)+E_U(d)),\qquad
T_{U,0}=(E_U(d),-E_U(d)).
$$

Here $B_U(d),E_U(d)$ are the magnetic and electric contractions of the complete clovers joined by the straight adjoint temporal line, averaged over base sites on that field. The spin traces and orientations are given in the [original leading Ward calculation](../../b08_numerator_conditioning/mass/full_ward_numerator_calibration.md). In particular the right $\gamma_0$ of $S$ acts on $P_+$ at this order.

Absorb the hot-to-cold Wilson factor into the mass-independent positive odds $u$; a common cold factor does not affect zeros. Write $S_j=S_{{\rm c},j}+uS_{{\rm h},j}$ and $T_j=T_{{\rm c},j}+uT_{{\rm h},j}$. Set $[S,T]=S_2T_1-S_1T_2$, the original numerator order. At degrees $12V-2t$ and $12V-2t-1$ in $z$, the raw two-history numerator has respective coefficient polynomials

$$
Q_0(u)=[S_0,T_0]=-2[B_{\rm c}(d)+uB_{\rm h}(d)]
                         [E_{\rm c}(d)+uE_{\rm h}(d)],\qquad
Q_1(u)=[S_1,T_0]+[S_0,T_1].
$$

Each has degree at most two in $u$. Averaging a product on a single history would omit the independent ordered cross terms. In the original coordinate $m$ the next coefficient is $Q_1+4(12V-2t)Q_0$, leaving the common-root test unchanged. No vacuum coefficient was omitted at either displayed order. The term at relative order four would need the field-dependent vacuum loop.

### From the coefficient test to fixed physical weights

It suffices to certify that the two exact coefficients have no common **positive real** zero. A nonzero Sylvester resultant suffices. The factorization of $Q_0$ also permits testing $Q_1$ directly at all its positive roots; if $Q_0$ has no positive zero the first coefficient suffices alone. Where both quadratic leading coefficients vanish, degree padding can create a common projective root at infinity and a vanishing padded determinant is inconclusive. All signs in a numerical test must enclose the coefficients of the actual normalized-link fields.

For each cap mass the measured [full-orbit enclosures](full_orbit.md) give a unique simple effective-odds root $r_*(m)>0$, with strictly positive partial numerator derivative in odds, and a strictly negative Ward denominator. The two positive oriented vacua are analytic and nonvanishing on the cap. Thus the required Wilson-weighted bare odds

$$
u_*(m)=r_*(m)\,Z_{\rm c}^{\rm f}(m)/Z_{\rm h}^{\rm f}(m)
$$

are analytic in a neighborhood of the cap. Let $P(m,u)$ denote the raw polynomial before division by the positive two-history normalization. If $u_*$ were constant on any subinterval then $P(\cdot,u_*)$ would vanish identically, forcing $Q_0(u_*)=Q_1(u_*)=0$. The coefficient certificate excludes this. Hence $u_*'(m)\ne0$ at some interior mass. At a mass with this property,

$$
\partial_m P(m,u_*(m))=-\partial_uP(m,u_*(m))\,u_*'(m)\ne0 .
$$

The partial derivative in odds inherits its positive sign from the effective-odds polynomial, since the odds change is linear with positive factor at each mass and the positive normalization multiplies a vanishing numerator. Fixing $u$ to that value gives a simple zero at fixed positive mass-independent bare weights, with nonzero denominator. By the inverse function theorem an open interval of bare odds has this property. The resultant alone specifies neither the orientation nor a numerical lower bound on the mass slope, and does not imply uniqueness of the zero on the whole cap.

**Measured coefficients.** I independently extracted each straight electric contraction as the first mixing component, and each straight magnetic contraction as minus half the sum of the two supercurrent components. I enclosed the two exact roots of their affine mixtures by rational interval division, substituted each into the four ordered terms of $Q_1$, and obtained the following strict bounds from the [returned heavy rows](../physical_period/heavy_orbit_rows.json). The period-39 pair consists of the eight- and sixteen-sweep **cold** fields. There I inflated every reported row component by $2^{-100}$ before taking any ratio or product.

| Orbit pair | Straight root | $10^6u$ | $10^{15}Q_1(u)$ |
|---|---|---:|---:|
| $36$, cold/hot | electric | $(368701,368703)$ | $(-7278659,-7278634)$ |
| $36$, cold/hot | magnetic | $(172813,172814)$ | $(32460510,32460567)$ |
| $39$, cold/cold | electric | $(35066,35067)$ | $(87549621,87549688)$ |
| $39$, cold/cold | magnetic | $(-310186,-310185)$ | $(-43825519,-43825343)$ |

Thus neither measured pair has a common **complex** root of its first two mass coefficients. The direct [resultant replay](../physical_period/replay_heavy_orbit.py) gives $-2284765426<10^{40}\operatorname{Res}< -2284402564$ at period 36 and $-7364584162<10^{40}\operatorname{Res}<-7364530407$ at period 39. At period 39 the inflation includes the full fundamental center average: both matched surface prices exceed $7/10$, and the closed-surface probability is bounded there by the replay. The centered straight row is bounded by $288$ and the next by $288\cdot3t$, using the spatial hopping norm three. Flat lifts leave each row unchanged, and twice that bound times the defect probability is below $2^{-100}$.

**Exceptional target masses.** Let $D=12V-2t$ be the upper mass degree of the two-field numerator polynomial $P(z,u)=A(z)+B(z)u+C(z)u^2$. Opposite signs of $A$ and $C$ at one real mass give nonzero discriminant and hence squarefreeness in $u$ over $\mathbb C(z)$. The two computed heavy coefficients exclude every constant complex odds root. Consequently $P$ and $\partial_zP$ have no common $u$ root over an algebraic closure of $\mathbb C(z)$. Indeed a common root has an analytic branch away from the finite discriminant and leading-coefficient zero set, where implicit differentiation would give zero derivative everywhere on that branch. Its constant value would make $P(\cdot,u)$ identically zero. A scalar content factor in $z$ is a unit over $\mathbb C(z)$; at a mass with opposite pure signs it also cannot vanish. Thus $\operatorname{Res}_u(P,\partial_zP)$ is a nonzero polynomial in $z$ of degree at most $2D+2(D-1)=4D-2$, by the Sylvester determinant. Every critical point of a simple-odds branch is among its zeros. There are at most $80621470$ exceptional masses for period 36 and $111045062$ for period 39. Away from those exceptional masses on a verified branch, choosing the corresponding single constant bare odds gives a transverse mass zero precisely there.

At period 36, on the specified fundamental lifts, all the coefficients of $P$ are algebraic after absorption of the fieldwise constant Wilson factors into $u$. Indeed the inputs are binary dyadic components divided by square roots of their positive rational squared norms; the spin traces, finite-dimensional Pfaffians and finite sums preserve algebraicity. The same holds for the nonzero exceptional polynomial. In particular the transcendental mass $m=\pi/32768$ lies in the proved cap and gives a simple mass zero at the constant odds $u_*(\pi/32768)$. The center-saturated period-39 polynomials involve additional real Wilson weights, and the explicit transcendental-mass argument does not apply to them.

At period 39 one endpoint with a simple positive-odds root and nonzero determinant already gives an open one-sided mass interval inside the cap, by analyticity. I also checked the orbit endpoint intervals with all components widened by $2^{-60}$: at either endpoint the normalized numerator is below $-120\cdot10^{-18}$ at odds one and above $60\cdot10^{-18}$ at odds $11/10$, with $\widehat\delta>38000\cdot10^{-18}$ throughout these odds. The two period-39 cold center prices both exceed $7/10$. Once the endpoint fields are identified with their heavy receipts, there are transverse interior mass zeros arbitrarily close to each such endpoint, using fixed bare odds selected for the individual target mass.

### An exact nonzero resultant and the generic theorem near the measured fields

At $N=36$, put a static Cartan link $\exp[-i\sigma_3\phi(x_1)]$ in direction 2 and $\exp[-i\sigma_3\psi(x_3)]$ in direction 0, with all other links the identity. The only possible curvatures are magnetic $12$ and electric $03$, both in the third colour. Every adjoint hop fixes that colour. In the first field take both angle increments constant $\pi/6$; the links close since $36\pi/6=6\pi$. In the second take

$$
\phi(j+1)-\phi(j)=\arcsin[\tfrac12\sin(2\pi j/3)],\qquad
\psi(j+1)-\psi(j)=\arcsin[\tfrac12\sin(\pi j/2)].
$$

Each angle sequence closes by oddness over a full number of periods. The four-leaf clover of a sequence with sine of its increments $\tfrac12\sin(pj)$ has profile $[\sin(pj)+\sin(p(j-1))]/2$ up to the orientation sign. Its spatial mean square is $\tfrac12\cos^2(p/2)$. The uniform-increment clovers have absolute value $2\sin(\pi/6)=1$. Thus the first field has $B_{\rm c}=E_{\rm c}=1$; the second has $B_{\rm h}=1/8$ and $E_{\rm h}=1/4$. The time displacement leaves these static profiles unchanged.

On the second field the two profiles have disjoint spatial Fourier support, so all spatially averaged mixed-plane terms vanish. For a real profile of wavevector supported on a single spatial axis, its autocorrelations with forward and backward shifts are equal. The two complementary spin projectors then sum to the identity **even at an endpoint insertion**. Summing the three axes weights the original straight contribution by $2+\cos p$ for each position of the spatial hop. Constant profiles instead have multiplier three, including on the first field where mixed straight spin traces vanish. The $d+1=t$ hop positions therefore give

$$
\begin{aligned}
Q_0(u)&=-2(1+u/8)(1+u/4),\\
Q_1(u)&=-2t\left[(3+3u/16)(1+u/4)+(1+u/8)(3+u/2)\right],\\
Q_1(-8)&=3t,\qquad Q_1(-4)=-t,\qquad
\operatorname{Res}_u(Q_0,Q_1)=-3t^2/256=-27/16 .
\end{aligned}
$$

Here $u$ includes the ratio of the two constant Wilson factors as above. I checked both spatial correlations by direct exact summation over 36 lattice positions and obtained the same rational resultant by polynomial elimination.

Every coefficient of $Q_0,Q_1$ is real analytic on the connected compact product of the two fundamental link manifolds $SU(2)^{4V}\times SU(2)^{4V}$: it is a finite sum of products of plaquette clovers, adjoint transports and spin matrices. The explicit fixture proves the resultant is not identically zero. Its nonvanishing set is open, dense and of full product Haar measure. For the last assertion, in analytic coordinate boxes the zero set of a nonzero analytic function has Lebesgue measure zero: take the least nonzero transverse derivative locally, or slice by one variable and apply the one-variable identity theorem and Fubini inductively to the analytic Taylor coefficients. Analytic continuation on the connected manifold excludes any box on which all coefficients vanish identically.

The certified cap signs for the two measured fields at odds $0,2/3,71/100,\infty$ and the strict denominator bound throughout the compact odds strip persist for all field pairs in a neighborhood by uniform continuity and the spatial accretivity margins. Thus **in arbitrarily small neighborhoods of the two measured orbits, almost every pair** has a transverse cap mass zero at some fixed positive bare odds. The finitely represented measured pair requires its own direct coefficient test for that same conclusion at its exact coordinates. An unrestricted continuous pair distribution assigns a positive mass to the open neighborhood; this statement concerns the existence of a suitable weighting of each selected pair.

### Original Haar integration on two open components

Take disjoint small tubes in the **fundamental** link space about the two compact orbits of vertex gauges and spacetime translations. The orbits are distinct because their measured full-orbit numerators have opposite signs. Give the link space its gauge- and translation-invariant product Riemannian metric. Each compact orbit is a finite union of smooth compact homogeneous submanifolds, and its dimension is at most $3V$ inside an ambient space of dimension $12V$. In a sufficiently small tubular neighborhood the integral of the strictly positive Wilson density with respect to product Haar is continuous and strictly increasing with radius, starting at zero. Hence the two radii can both tend to zero with the ratio of their **Wilson-weighted Haar volumes** exactly the desired $u$. The radii, their invariant union and the physical Wilson action are mass independent.

On each tube integrate the complete raw one-history vectors and vacuum with their original mass-polynomial coefficients against that Wilson density. Invariance permits replacing each integrand by its full gauge and translation average. The latter is constant on the central orbit, and converges uniformly to that constant as the tube shrinks, also for its first mass derivative on a closed neighborhood of the simple zero. This follows from compactness and the finite polynomial dependence. Dividing each component by its own Wilson-Haar volume and combining with the fixed ratio gives uniform $C^1$ convergence to the reference mixture. The positive vacuum and nonzero Ward denominator persist locally. Two masses on opposite sides of the simple zero retain their signs, and the derivative throughout a small intervening interval retains its strict sign. Thus the **original** Wilson–Majorana law conditioned only on the union of the two open tubes has a simple interior mass zero for sufficiently small radii. This existence statement gives no lower bound on the unrestricted probability of that union.

If all fundamental center lifts are also retained, the vacuum stays constant on a given adjoint field, but the fundamental clovers can change. The same argument would require the two orbit rows on the cap and the two hopping coefficients averaged with their true center Wilson probabilities, or error bounds preserving all tests. The [equal-bare-odds center-saturated calculation](../physical_period/physical_orbit_measure.md) suppresses the hot component and does not supply that comparison at tuned odds.

For the two period-39 cold components the heavy test and matched endpoint test allow the stronger center-saturated construction. Include every center flip in the compact group defining each tube. Haar measure and the tube are invariant under this group. Before passing to the central orbit, average the entire **Wilson-weighted** raw observable and divide by the separately averaged Wilson density. This yields the correct Wilson probabilities of all lifts, including their common stabilizer multiplicities, because the orbit pushforward of group Haar is the invariant measure. The Wilson density alone changes under a nonflat center flip. Uniform convergence of these two averages and their mass derivatives follows on compact mass sets with the same positivity as above. The Wilson-weighted volumes of the two tubes remain continuously tunable.

One can also keep a selected transverse mass **exactly fixed** in either tube construction. Choose a small odds interval about $u_*(m)$ on which the limiting atomic mass derivative keeps its strict sign and the determinant stays away from zero. At the target mass the limiting numerators at the two ends have opposite signs by the simple odds root. Fix the first radius sufficiently small and vary the second continuously to sweep out those Wilson-Haar odds. The two radii then tend uniformly to zero as the first radius tends to zero. The uniform $C^1$ comparison preserves the two signs and the nonzero mass derivative throughout this odds interval. Continuity of the integrals in the second radius gives a single intermediate radius at which the physical restricted numerator vanishes exactly at the chosen mass. The resulting union of open sets is held fixed under mass differentiation.

### All centers at period 36 and a prescribed transcendental mass

The two **cold** fields at period 36, after eight and forty-eight sweeps, admit the whole center sum on both components. I matched all 36 origins of each degree-six mass curve to its heavy-field digest, enclosed each centered row by the closed-surface probability error at $h>1/1024$, and evaluated the products on all 32 mass cells. Uniformly on the cap the normalized numerator multiplied by $10^{18}$ is below $-376$ at effective odds $1/4$ and above $736$ at $1/3$. Throughout that odds strip the normalized denominator times $10^{18}$ exceeds $10140$. The pure components have opposite numerator signs. After inflating **every** one of the two heavy coefficients of both components by $2^{-100}$, I obtained $3750487900<10^{40}\operatorname{Res}_u(Q_0,Q_1)<3750498937$. The [mass-cap replay](../physical_period/replay_transverse_cap.py) and [coefficient replay](../physical_period/replay_heavy_orbit.py) retain the true Wilson center weights through these error bounds.

The strict certificates persist on an open neighborhood of this pair. Rational unit quaternions are dense by rational stereographic parametrization of the three-sphere. Approximate all its finitely many links by such quaternions within the neighborhood. Every center lift then has rational plaquette half-traces and rational Wilson energy $E$. At $\beta=4\log36$, its Wilson factor $36^{-4E}$ is positive algebraic. All center-summed mass coefficients are consequently algebraic, also after division by their mass-independent positive Wilson normalization. The preceding transcendental-mass argument and the exact-radius construction give a transverse zero at $\pi/32768$ for an all-center, positive-Haar restriction chosen arbitrarily close to the measured pair.

### Fixed-mass genericity on the entire period-36 cap

In fact **every prescribed real mass in the cap**, including $m=0$, can be attained by arbitrarily nearby orbit pairs and an all-center Haar restriction. For this conclusion fix the mass before taking a generic pair. We exhibit a field family for which $\operatorname{Res}_u(P,\partial_mP)$ is nonzero throughout the cap. The two-field numerator here is the raw product, with the Wilson factors of each full center fiber absorbed into the positive, mass-independent odds. All its coefficients extend real analytically over the entire pair of fundamental link manifolds, including Dirac singularities, by the complementary-Pfaffian formula and the positive center Wilson normalization.

Use the preceding static Cartan construction with $\phi$ along direction 2, varying in $x_1$, and $\psi$ along direction 0, varying in $x_3$. For each field take **both** corresponding angle increments to be $\arcsin[\epsilon\sin(pj)]$, with $p=\pi/3$ in the first and $p=\pi/2$ in the second; take both initial phases zero. The angles close by the oddness of their increments over full periods. The two nonzero four-leaf clovers are spatial sinusoids in distinct directions, with the same mean square $(1+\cos p)\epsilon^2$. On the reference lift the free neutral colour is selected at both ends. Spatial averaging kills mixed-plane terms by their disjoint Fourier supports and cancels all pieces odd under $p\mapsto-p$ within each plane.

At separation $u$ write $J_u$ for the scalar free thermal Fourier coefficient after the spatial mode is fixed. Put $a=2+m-\cos p$, $c=(a^2+2-\cos^2p)/(2a)$ and $q=(c+\sqrt{c^2-1})^{-1}$. For $0<u<36$ the geometric image sum gives

$$
J_u=\frac{q(q^u-q^{36-u})}{a(1-q^2)(1+q^{36})},\qquad
g_+(u)=aJ_u-J_{u+1},\qquad g_-(u)=aJ_u-J_{u-1}.
$$

Indeed the scalar symbol at temporal momentum $k$ is $(a^2+1+\sin^2 p-2a\cos k)^{-1}$. Multiplication by $a-\cos k\mp i\sin k$ gives the two time-spin components of the free inverse after pairing the opposite spatial modes. Both time images have the original antiperiodic sign. Applying the centered spin traces at $t=12$ gives, after division by $\epsilon^2$,

$$
\begin{aligned}
M_p&=(1+\cos p)(2J_{12}-J_{10}-J_{14}),\\
L_p&=(1+\cos p)[2a(J_{13}-J_{11})-(J_{14}-J_{10})],\\
S+T&=(M_p,L_p),\qquad T=(-M_p,L_p).
\end{aligned}
$$

Here the electric supercurrent cancels the mixing sink in $S+T$ already at the operator level. For the magnetic trace $M_p$ and $L_p$ are respectively the centered differences of $g_+-g_-$ and $g_++g_-$, with the two-spin trace and the centered factor $1/2$ included. Thus $[S,T]=[S+T,T]$. Before the rare center defects, the reduced numerator is $-2(M_{\pi/3}+uM_{\pi/2})(L_{\pi/3}+uL_{\pi/2})$. Differentiation must act on $a,c,q,J$, and hence on each of the two responses in both fields.

The two reference rows and their single-orbit determinant also have forms valid at any period with $p=2\pi k/N$ and $0<t<N/2$, with the temporal images replaced by $q^{N-u}$. Put $s_p=1+\cos p$, $y=q^{-1}-q$ and $W_t=(q^{2t}-q^{2(N-t)})/(1+q^N)^2$. Then

$$
M_p=-\frac{s_p y}{a}\frac{q^t-q^{N-t}}{1+q^N},\qquad
L_p=-\frac{2s_p(a-c)}a\frac{q^t+q^{N-t}}{1+q^N} .
$$

The two mass-row projections divided by $\epsilon^2$ are $(4s_p[g_+(t)+g_-(t)],0)$ since the magnetic and electric autocorrelations have equal amplitude. The single-orbit normalized products, each divided by $\epsilon^4$, are

$$
-\frac{4s_p^2 y(a-c)}{a^2}W_t\quad(P),\qquad
-\frac{16s_p^2(a-c)^2}{a^2y}W_t\quad(\widehat\delta).
$$

For $3\mid N$, $N\ge36$, choose $k$ nearest $N/6$. Then $|p-\pi/3|\le\pi/N$, and $2a(a-c)=2(1-\cos p)^2+2(2-\cos p)m+m^2>0$ throughout the cap. Both products are strictly negative on the reference lift, including at zero mass. The calculation uses the complete spacetime average, and the chosen field action tends to zero at fixed period as $\epsilon\to0$.

At $\epsilon=0$ the fine links are identity on the reference lifts. Both fields and **both charged adjoint colours**, as well as the neutral colour, have the same free Wilson matrix at every mass. Their complete vacuum and mass log derivative coincide: $\partial_m\log Z^{\rm f}=\tfrac12\operatorname{Re}\operatorname{Tr}D_m^{-1}$ sums all colours. Divide the exact raw numerator by $\epsilon^4(Z_{\rm free}^{\rm f})^2$. The two ratios $Z^{\rm f}_{p,\epsilon}/Z^{\rm f}_{\rm free}$ converge to one and their mass derivatives to zero, uniformly on the cap, by positivity on a compact neighborhood of the free family. This common normalization leaves the property of having a simultaneous zero of $P$ and $\partial_mP$ unchanged, since at a zero its mass derivative merely multiplies $\partial_mP$ by the same nonzero scalar. A distinct mass-dependent rescaling on the two components would require its relative derivative.

For any center configuration the two clovers have norms at most $2\epsilon$ per plane, since a center sign multiplies each plaquette leaf by $\pm1$. The source spatial average and summed sink give an upper bound $64/h$ for each scaled $S+T,T$ row and $64/h^2$ for its mass derivative using four spin columns. At the free limit $h>1/1024$ follows from the antiperiodic kinetic floor $1-\cos(\pi/36)\ge2/36^2$ throughout the prescribed cap. All signs share the same adjoint matrix and vacuum, so their conditional probabilities depend only on the Wilson weight, independently of mass. At $\epsilon=0$ all reference half-traces equal one. With $q_0=80/36^8$, the [closed-surface count](center_surface_price.md) gives defect probability at most $y/(1-y)<10^{-57}$, where $y=6\cdot36^4q_0^6/[80(1-q_0)]$. Every flat sign agrees with the reference clovers. In the $\epsilon\to0$ limit the center correction to each scaled value and derivative is therefore less than $128\cdot1024^2\cdot10^{-57}<10^{-43}$. The center distribution itself converges to this vacuum-limit distribution as $\epsilon\to0$. The normalized rows divided by $\epsilon^2$ converge with their mass derivatives uniformly, since there are finitely many center signatures, each clover vanishes to first order or higher, and the free inverse is bounded throughout the cap.

The [exact interval replay](replay_fixed_mass_fixture.py) subdivides the full mass cap into 64 equal closed intervals. It uses dyadic outward products, reciprocals and square roots at 140 fractional bits. It differentiates the displayed formulas by the product, square-root and quotient rules. **Each** of the four limiting row components in each field is independently enlarged by $10^{-43}$ in both value and derivative. For quadratic coefficients $A,B,C$ of the numerator in increasing powers of odds, and $A',B',C'$ of its derivative, the resultant is $(CA'-AC')^2-(CB'-BC')(BA'-AB')$. The resulting rigorous interval across all 64 cells is

$$
-20598 < 10^{40}\operatorname{Res}_u(P,\partial_m P)<-6407
$$

for the normalized, center-summed limiting numerator. Uniform convergence in $C^1$ and continuity of this polynomial expression give an actual sufficiently small, nonzero $\epsilon$ for which the fixed-mass resultant is nonzero everywhere on the compact cap.

Now fix any target $m$ in that cap. The nonvanishing example proves that the real analytic function of the two link fields $\operatorname{Res}_u(P(m,u),\partial_mP(m,u))$ has open, dense, full-Haar-measure nonvanishing locus. In the neighborhood of the measured cold eight- and forty-eight-sweep orbits intersect it with the strict all-center cap conditions. The positive effective-odds root there gives a corresponding positive mass-independent bare odds. At this zero the mass derivative cannot vanish by the fixed-mass resultant, and the denominator remains positive. The single-indicator radius construction above preserves the zero **at the prescribed target**. For a countable set of targets, including all rational masses in the cap, one may take a single nearby pair in the full-measure intersection; its selected odds or conditioning event can depend on the target. The argument for an individual target imposes no simultaneous monotonicity on the odds branch of either measured pair.
