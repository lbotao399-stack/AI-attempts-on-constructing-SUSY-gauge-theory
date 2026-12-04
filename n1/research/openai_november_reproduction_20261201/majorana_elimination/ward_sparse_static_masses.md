# Sparse static mass perturbations and the physical Ward Wronskian

Wilson–Majorana B08/C14, [issue 107](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107). The November massive-QCD calibration transports a marked density along its original trajectory and matches the resulting test at the base scale. The following perturbation retains every original field, gauge link and clover. Its maximum mass shift and the fraction of sites shifted both tend to zero. Nevertheless the perturbed physical-time Wronskian divided by the smallest unperturbed Wronskian eigenvalue tends to zero exponentially on the thermal comparison scale. [November massive-QCD calibration](https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Target/Calibration.lean#L158-L171) · [Homogeneous physical Wronskian, (2)](full_spatial_physical_clock.md)

## Exact uniform real-part gap

With the canonical Wilson normalization, let $D_W$ be the Dirac operator at real static mass $m(\boldsymbol x)$, antiperiodic in time. One may also impose [highest scalar insertions](ward_static_mass_saturation.md) on a set $S$ of spatial columns. In that case the active operator is the compression to the complementary sites. In the calculation below a function on the complement is extended by zero at $S$. The real part of $D_W$ as a quadratic form is the mass plus the covariant half-Laplacian in the four directions: a positive link $(y,z)$ contributes $\|\psi_y-U_{yz}\psi_z\|^2/2$, using the adjoint transporter and the fermion seam. The gamma-dependent first differences are skew-adjoint. Dropping the nonnegative time differences and using $\|\psi_y-U_{yz}\psi_z\|\ge|\|\psi_y\|-\|\psi_z\||$ bounds the real part from below by the smallest eigenvalue of the scalar periodic spatial half-Laplacian plus the given potential, with the same zero extension.

This lower bound is the minimum over all gauge fields. Take identity spatial links and a spatially constant lift of an adjoint rotation by $\pi$ on the temporal seam alone. Choose a color in its $-1$ eigenspace and a fixed spin vector. The time-independent scalar ground vector times these two vectors has zero covariant temporal difference, including the fermionic seam. Its Rayleigh quotient equals the scalar minimum. This determines exactly the best uniform real-part bound. It also identifies the profiles for which this argument gives a strictly positive oriented Pfaffian: if the minimum is positive, the Dirac matrix is invertible at every field and stays invertible along a common upward mass shift. The real Pfaffian has positive sign at large mass by its leading oriented coefficient.

## A site mass in each spatial box

Partition each coordinate circle into $\lceil N/s\rceil$ intervals of length at most $s$. Choose any site $z$ in each product box and add a positive scalar mass $\tau$ there at every time. On a box of volume $M$, write $E$ for half the sum of squared differences along its internal edges. Dropping all interbox edges gives a Neumann quadratic form. Write $\bar f$ for the mean of a scalar function $f$ on this box.

For side lengths $n_i\le s$ the normalized products of one-dimensional discrete cosine modes are eigenvectors. Their squared amplitudes are bounded by $8/M$. Their eigenvalues are $\sum_{i\;\mathrm{spatial\ axes}}(1-\cos(\pi k_i/n_i))\ge2|k|^2/s^2$, where $0\le k_i<n_i$. For $r=\max k_i\ge1$ there are at most $(r+1)^3-r^3\le7r^2$ modes. Summation of squared amplitudes divided by nonzero eigenvalues and Cauchy–Schwarz therefore give
$$
 M|f(z)-\bar f|^2\le 28s^2(s-1)E,\qquad
 \|f-\bar f\|_2^2\le s^2 E/2 .
$$
In the mean estimate use $\sqrt M|\bar f|\le\sqrt{M/\tau}\sqrt{\tau|f(z)|^2}+\sqrt{28s^3}\sqrt E$. The sum of the mean square and the variance yields
$$
 E+\tau |f(z)|^2\ge
 \frac{\tau}{s^3(1+28\tau+\tau/(2s))}\,\|f\|_2^2 .
$$
Let $\rho=\lceil N/s\rceil^3/N^3$ be the pin density. The constant scalar trial function has potential energy $\tau\rho$ per unit norm. Consequently these two quantities bound, from below and above respectively, the optimal uniform excess in the real-part gap above any constant background mass. Dividing by $\tau\rho$ gives a limit of one for $s/N\to0$, $\tau\to0$, independently of the positions of the pins in their boxes.

## Vanishing mass shifts on the original source hierarchy

Take $N=3t$, $\beta=4\log N$ and the homogeneous mass $-b/\beta\le m\le C_0/\beta$, with $0<b<77/100$ and fixed $C_0>0$. Use the scale $R=2\lfloor c_*\beta^{1/64}/2\rfloor$ from the homogeneous thermal bound. Set
$$
 s=\lfloor R^{1/12}\rfloor,\qquad \tau=R^{-1/4}.
$$
Both $\rho$ and $\tau$ tend to zero. The shifted masses eventually lie inside $[-1/2592,1/2592]$. At the pins they exceed the upper end of the homogeneous running strip. The full original Dirac matrix has Hermitian part at least $a=1/(2\sqrt R)-b/\beta>0$ eventually by the preceding bound.

Conjugate the Dirac matrix by the exponential of $\eta$ times the periodic temporal distance from a source slice, with $\eta=\log(1+a/2)$. Only the forward and backward time hops change. They act on orthogonal temporal spin-projector sectors, and each weighted shift changes by at most $e^\eta-1=a/2$ in operator norm. The unweighted inverse norm is at most $1/a$. The inverse block between slices a distance $d$ apart therefore has norm at most $2e^{-\eta d}/a$. The bound holds on every gauge field. Positivity of the Pfaffian preserves it on division by the shifted signed vacuum.

Use the double spatial sheet versions of the original electric and magnetic marks on both profiles; for the homogeneous law they equal the translation-invariant physical readings with the prescribed normalization. Each clover is bounded, and the gluino in an electric clover also sits at its center. Every specified row is bounded by a fixed polynomial in $N$ times $e^{-\eta d}/a$. The entries of the positive current Wronskian $\mathcal W(t)$ are sums of two-row products with the nearest clock at $t-1$. Thus the norm of the shifted Wronskian is bounded by a fixed polynomial in $N$ times $e^{-2\eta(t-1)}/a^2$. On the homogeneous law the known smallest eigenvalue is at least $c g^4 R^{-17}e^{-64(t-R)/R}$, where $g^2=4/\beta$. Since $R\eta\to\infty$,
$$
 \limsup_{\substack{N\to\infty,\,3\mid N\\\mathrm{thermal\ periods}}}
 \frac{R}{N}\log
 \frac{\|\mathcal W_{\rm shifted}(N/3)\|}
      {\lambda_{\min}\mathcal W_{\rm homogeneous}(N/3)}
 =-\infty .
$$
These are the same complete marks evaluated at two specified mass profiles. The estimate identifies a loss of relative accuracy that a vanishing maximum mass change and a vanishing spatial density alone do not bound. The homogeneous fixed-negative numerator retains its separate sign condition.

## A fixed-negative certificate with maximal scalar insertions

On the entire bare cap there is a second explicit comparison at the original endpoint $m=-1/2592$. Choose $s=17$, balance the interval lengths on each coordinate (they differ by at most one), and impose the top scalar coefficient at one central site of each box, at every time. On the reference cube $[-8,8]^3$ let $v$ be zero at the center and solve the Neumann half-Laplacian equation $Wv=1$ elsewhere. Reflection and permutation of the three coordinates reduce the system to 164 unknowns. The [exact rational replay](check_ward_static_pin_cells.py) verifies every original orbit equation, $0<v<2390$ off the pin and monotonicity in each absolute coordinate. Center each shorter box inside the reference cube; either of the two middle sites of an even interval works. Every removed outward edge has $v$ nondecreasing along it, so the shorter-box operator still has $Wv\ge1$ off the pin.

For a scalar $f$ vanishing at the pin, subtract $\sum_{y\ne z\;\mathrm{sites}} (Wv)_y|f_y|^2/v_y$ from its Dirichlet energy. Grouping by edges leaves half the sum over active–active edges of $v_yv_{y'}|f_y/v_y-f_{y'}/v_{y'}|^2$. This proves a scalar floor $1/2390$, including at the truncated boxes. The surviving Wilson operator therefore has real-part gap at least
$$
 \frac1{2390}-\frac1{2592}=\frac{101}{3097440}>0 .
$$
The limiting saturated fraction is $1/4913$. Conversely the scalar trial equal to one on the active sites and zero elsewhere has energy at most $3\rho/(1-\rho)$ per unit norm for any saturated fraction $\rho<1$. At the fixed negative endpoint, a positive real-part gap uniform in the gauge links requires $\rho>1/7777$. This last bound concerns strict accretivity; invertibility can persist when that bound fails.

## Exact elimination for the unrestricted original law

Keep all physical fields at the original homogeneous mass $|m|\le1/2592$. Use the same central columns $S$ as the residual coordinates, and call their complement $H$. The preceding certificate makes the principal block $D_H$ invertible at *every* gauge field, with inverse norm at most $1/g$ for $g=101/3097440$. Its oriented Majorana Pfaffian $p_H$ is positive. With the complement first, write the original skew matrix $A=C D_W$ as
$$
 A=\begin{pmatrix}A_H&B\\-B^T&A_S\end{pmatrix}.
$$
The unit-Jacobian shear $\lambda_H=\xi_H-A_H^{-1}B\lambda_S$ leaves the quadratic kernel $A_H$ on $\xi_H$ and $A_S+B^TA_H^{-1}B$ on $\lambda_S$. Moving complete twelve-generator sites preserves the Berezin order. Thus the original oriented Pfaffian equals $p_H$ times the oriented Pfaffian of the reduced matrix. This is the original-site Majorana application of the November source-preserving shear. [QCD Gaussian marginal, lines 49–76](https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/QCD/Grass/Schur.lean#L49-L76) · [Source and orientation convention](sparse_wilson_majorana_endpoint.md)

For any original source polynomial apply the same substitution in that polynomial before taking its normalized Gaussian integral in $\xi_H$. This keeps every short contraction and the source terms on the residual fields. The residual Grassmann integration requires no inverse of the reduced kernel. The identity holds at its zeros and applies to the two Ward histories separately. This uses the [existing coordinate-elimination identity](coordinate_decimation.md) with static columns and the all-period cell gap just proved. The reduced dimension is $12r$ for $r=N\lceil N/17\rceil^3$. In particular at period 48 this is $15552$ components from $63700992$. Evaluating the complementary Pfaffian and its source contractions is still required.

There is a bound for the reduced matrix that does not pay $1/g$. Write $W_H$ for the compressed positive Wilson half-Laplacian and $T=(4+m)I-D_W$ for the Wilson hopping term. Then $\operatorname{Re}D_H\succeq(101/1296)W_H$ follows from $W_H\succeq I/2390$. Use the projected crossing-bond estimate from [signed retained pressure, (3)](signed_retained_pressure.md). For $u=D_H^{-1}T_{HS}v$, let $x^2,y^2$ sum the squared outgoing and incoming spin projections of $u$ on crossing bonds. There are no temporal crossing bonds. The two projections at the $H$ endpoint are complementary. If $a^2$ sums the corresponding outgoing components of $v$ on $S$, then
$$
 x^2+y^2\le2\langle u,W_Hu\rangle
 \le (2592/101)\operatorname{Re}\langle u,T_{HS}v\rangle
 \le (2592/101)ay .
$$
Completing the square gives $x\le(1296/101)a$. On the residual columns each of the three spatial directions contributes at most one full spin norm to $a^2$ and to its incoming counterpart for a test vector. Therefore the norm of $T_{SH}D_H^{-1}T_{HS}$ is at most $3888/101$. Distinct central columns are nonadjacent for the balanced intervals at $N\ge36$. Only the diagonal and the unit-norm temporal hop remain inside $D_{SS}$, giving $\|D_{SS}\|\le5+1/2592$. Multiplication by $C_S$ preserves the norm, so the reduced matrix has norm less than $44$.

Exponentially localized entries follow already on every gauge field. Conjugation by the exponential of $\eta$ times the periodic four-dimensional lattice distance from one site changes each directed spin-projector pair by at most $e^\eta-1$. The sum over the four directions costs at most $4(e^\eta-1)$. Taking $\eta=\log(1+g/8)$ gives inverse entries on $H$ bounded in norm by $(2/g)e^{-\eta\,\mathrm{dist}}$; the two neighboring hops in the reduced kernel add at most two to the distance allowance.

Write $Z_H$ for the partition with density $e^{-\beta E}p_H$, where $E$ is the Wilson plaquette energy. The local scalar-source coefficient estimate and its spatial return bound give $0<Z_H/Z(m)\le c(m)^{6r}$. Indeed the coefficient of the sixth power of the scalar shift at every residual site saturates precisely these sites. Here [the scalar return estimate, (1)–(2)](signed_retained_pressure.md) gives
$$
 c(m)\le \frac{1}{64}\sum_{\substack{0\le j\le6\\\mathrm{binomial\ multiplicities}}}\binom{6}{j}\frac1{1+m+j}
 \le \frac{2592}{2591}\frac{127}{448}<\frac{2}{7}.
$$
The last finite sum at $m=0$ follows by integrating $(1+t)^6$ from zero to one. Under the positive probability with partition $Z_H$, the mean of the oriented reduced Pfaffian is $Z(m)/Z_H$, and its modulus is bounded by $44^{6r}$ fieldwise. For the original unsigned partition $Z_{\rm abs}$ this proves
$$
 \frac{Z(m)}{Z_{\rm abs}(m)}
 \ge [44 c(m)]^{-6r}>13^{-6r}.
$$
The estimate is deterministic in the retained coordinates and keeps both temporal arcs. It gives a signed-vacuum price for exact source reduction. The mixed Ward numerator on this positive reference still contains the residual Pfaffian and source polynomial on each history.

Li Botao, human operator. OpenAI Codex, calculation. Distinct internal OpenAI Codex reviewer `transfer_review` independently checked the variational equality, the 164 cell equations, the weak-pin bound the comparison with the original thermal Wronskian and the orientation of the full source reduction.
