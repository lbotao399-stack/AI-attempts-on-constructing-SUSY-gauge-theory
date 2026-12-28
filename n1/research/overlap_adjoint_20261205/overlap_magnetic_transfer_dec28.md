# A quantitative finite-grid count for the occupied projection

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Li Botao, operator. OpenAI Codex GPT-6 /root.
Adjoint overlap after D08, D09 and F05. Magnetic reference for U14–U17.
Input main **bfb7a921d0057696512c8b93a2c8dcc48c003eb8**.

Use [the two-plane P reference](overlap_magnetic_reference_dec28.md),
[Band §2](../mass_gap_20261227/gap_twisted_band_dec27.md),
[Bands §§1–3](overlap_occupied_bands_dec24.md) and
[Stationary](overlap_occupied_stationary_dec24.md), including their
hypotheses. The [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
blob **693327be07b624cd7c98344da10f6c6bab533fbb**, pp. 947–949,
(118.5)–(118.6), supplies the smooth comparison prescription.
Here we use the four-spin adjoint column at each original lattice site,
the representation and seam of P in Reference §1, and the periodic
spin sign in the auxiliary integral. We use the symbol, path and stationary bounds. We replace
the spectral counting argument of Band §3.

**Claim.** On the $n^{-4}$ chord patch of the perturbed reference,
uniformly for $N\ge1$ and sufficiently large $n$, the space in
Band (5) has complex dimension four, entirely in physical plus.
The complementary singular values are bounded below by $c/n$.
Here one may take $c=\epsilon/192>0$ fixed before the spacing ratio $L$ and the
letter weight $h$, with a delay in $n$ allowed after $L$.

The [finite orbit proof](overlap_magnetic_orbits_dec28.md)
now supplies the two complementary estimates in the Lean chain
using only the sampled band and its graph. The smooth tests in
§§2–3 are an alternative analytic argument. Section 5 also uses
the smooth estimates for the optional continuum frame.

## 1. The sampled graph and the unperturbed comparison

Use the smooth comparison $M=L^N$, $j=4$, $\theta_M=1/M$ of
Bands (1). For the alternative smooth proof at the unperturbed
sampled connection take its occupied projection $H=P_M(U)$.
At the perturbed connection, including the
whole patch, use the orthogonal projection $F$ onto
$(1+C_0)\operatorname{ran}H$ with the **perturbed** $H$ and
$C_0=(1-H)G_0H$ of Band (1). Indeed
$$
 F=(H+C_0)(1+C_0^*C_0)^{-1}(H+C_0)^*,\quad
 HC_0=0,\quad C_0 H=C_0 .
$$
The absolute weighted row and column estimates with a submultiplicative
symmetric weight are explicit in
[graph_exact_weighted_closure](../mass_gap_native_graph_projection_20261228/ActualMagneticGraphClosure.lean).
For bounds $A,b$ on $H,C_0$ respectively with $b<1$, the two bounds
on $F-H$ are at most $2b+b^2+(A+b)^2 b^2/(1-b^2)$.
In the present application $A\le C$, $b\le C_L n^{-2}$
by Band (1), including the winding terms and the stationary sum.
For the count one may leave out the graph at the unperturbed end.

For either projection write $D_F$ as in Band (2), with $F=H$ at
the unperturbed end in this formula. Put $P_\pm=(1\pm\Gamma)/2$.
Then
$$
 \begin{aligned}
 D_F &=P_+F+P_-(1-F)=\Gamma(F-P_-),\\
 D_F^*D_F&=D_FD_F^*
        =P_+FP_+ +P_-(1-F)P_- ,\\
 \|D_Fu\|^2&=\|F P_+u\|^2+\|(1-F)P_-u\|^2 .
 \end{aligned}                                                     \tag{1}
$$
All grid norms without a subscript in this note are counting
$\ell^2$ with the physical spin and color product. In particular
the plus rank is $6n^4$, checked in [PhysicalGrid](MagneticGrid/PhysicalGrid.lean).

Write $D^0$ for the free periodic convolution with lifted matrix
coefficient $D^0(z)$ from site $o+z$ to $o$, before periodization.
The real momentum symbol is
$$
 D^0(p)=\frac{1+i\slashed v_M(p)}{1+v_M(p)\cdot v_M(p)},\qquad
 \left(\sum_{\substack{\mu=1,\ldots,4\\\mathrm{lattice\ axes}}}
           4\sin^2(p_\mu/2)\right)^{1/2}\|w\|\le C\|D^0(p)w\|.
                                                                    \tag{2}
$$
The value at zero is zero. In fact $D^0=\Gamma(P_M-P_-)$,
so the apparent pole in $v_M$ is removable by Bands (4)–(5).
For $p\ne0$ use
$\|D^0(p)w\|^2=\|w\|^2/(1+v_M(p)\cdot v_M(p))$ and Bands §2.
See also [the native smooth gradient](../mass_gap_native_smooth_band_gradient_20261228/NativeSmoothBandGradient947.lean).
With the Fourier convention $\exp(i p_\mu z^\mu)$ for the forward
shift, the value and derivative at the origin give
$$
 \sum_{\substack{z\in\mathbb Z^4\\\mathrm{lifted\ offsets}}}D^0(z)=0,\qquad
 \sum_{\substack{z\in\mathbb Z^4\\\mathrm{lifted\ offsets}}}
                 D^0(z) z^\mu=\gamma^\mu/2 .
                                                                    \tag{3}
$$
For the adjoint use $D^0(-z)^*$, which negates the first moment.
The coefficients have bounded moments of every fixed order with
a common exponential weight by the analytic strip. In
[WordMoment](MagneticGrid/WordMoment.lean) the magnetic kernel acts
on the inverse spin frame of Reference §2 at the offset with its
third coordinate reflected. Conjugating the Clifford matrices by
that spin frame and reflecting the third momentum gives exactly
(2), since the scalar factors are even in each component and
the vector transforms by the same reflection. This is a change
of variables in the entire lifted sum, including its winding terms.

Here is the comparison with the single ordered word used in Lean.
Use the fourth-power width $M=2k+1=L^N>1$ throughout, including
the unperturbed end. For the transported projection kernel $K_M$ of (118.6)
let $Q=K_M+K_M^*-1$. Its two terms agree since reversal
permutes the coordinate orders and the free kernels at opposite
offsets are adjoints. Hence $Q$ is the transported free involution
before spectral correction in Bands §3. Use the adjoint
action on each link including the seam, average over coordinate
orders and periodize with periodic spin. Write $\eta$ here for the
maximum fundamental chord of a plaquette. An exchange of neighboring
steps costs at most $2\eta$ on adjoint color by conjugation. The
central sign for the seam square acts trivially. In a product of
two such sums, sorting and canceling to a fixed shortest word costs
at most $2\eta(|z|_1+|z'|_1)^2$ at offsets $z,z'$. Here $|z|_1$
counts coordinate steps. For each fixed word the endpoint map on
sites is a permutation and the color action is isometric. Thus
the estimate holds in both absolute row and column sums, allowing
a fixed spin and color factor. The same proof holds with weight
$\exp(\lambda\,\mathrm{dist}(o,o'))$ for small fixed $\lambda>0$
and periodic lattice distance. After replacement, the free
convolution identity $(2P_M-1)^2=1$ cancels every nonzero lifted
coefficient. It gives the identity at zero. Hence $\|Q^2-1\|\le C\eta$
in these bounds. For $C\eta\le1/2$, the positive projection is
$$
 \tfrac12(1+Q(Q^2)^{-1/2}),\qquad
 \|(Q^2)^{-1/2}-1\|
 \le (1-C\eta)^{-1/2}-1\le 2C\eta .
$$
This follows from the absolutely convergent binomial series in
the weighted matrix norm. Sorting each single coefficient to the
order in [Shortest](MagneticGrid/Shortest.lean) costs at most
$2\eta |z|_1^2$ times its norm. Multiplication by $\Gamma$ and
subtraction of $\Gamma P_-$ are local. The two resulting errors
are bounded by $C\eta$ using the second moments. The graph at
the perturbed end adds its separate error above. Its transport
$H+C_0$ commutes with the site antiunitary by the real-link
identity of Bands §3 and the paired stationary rows of Stationary.
Full-period labels in those rows cost $C_L e^{-c_L n}$ at a reduced
rate by their recorded radius $n$, the other terms contain at least
one plaquette curvature. These give the bounds in Band (1).

Consequently $D_F$ differs from transport of $D^0(z)$ at the
actual links by at most $C_L n^{-2}$ in the two absolute bounds.
One may replace a patch link by the center link at additional
cost at most $2n^{-4}$ per step in adjoint color. The first
moment pays this cost even for paths winding many times. Here
the smooth center links are the Cayley links of Reference §1.
Only the first derivative at step zero and a uniform second
derivative bound are used. In every formula the constant $C$
may depend on the fixed smooth data, but is uniform in $M,L,N$.
The constants $C_L$ may in addition depend on $L$.
For an unscaled coordinate difference $\Delta$ and a fixed smooth
chart cutoff $\chi$, (2) therefore gives
$$
 \|\Delta(\chi u)\|\le C(\|D_Fu\|+n^{-1}\|u\|).                      \tag{4}
$$
Indeed compare $D^0(\chi u)$ with $\chi D_Fu$ in a chart with a
fixed positive margin. The cutoff and smooth transports each change
by at most $C|z|_1/n$ along short paths. Longer paths cost an
exponential tail. Here $|z|_1$ is the number of coordinate steps.
Use $C_L n^{-2}\le n^{-1}$ after the delay. The same argument by a
finite cover on which cutoffs are one, with one smooth edge transport
restored, gives (4) globally for each covariant difference of $u$.

## 2. Smooth testing at a scale depending on the grid

Take a fixed finite atlas of short flat coordinate charts with smooth
unitary color frames and real cutoffs $\chi_\alpha$ supported a fixed
distance inside, $\sum_{\alpha\ \mathrm{charts}}\chi_\alpha^2=1$.
Use one spin frame. For $\chi_\alpha u$ in this formula and below,
use the sampled cutoff at the site and the local color coordinates.
Write $W_n$ for the isometry from a chart grid into $L^2$ taking
the constant value $n^2 u(o)$ on the cube of side $1/n$ centered
at $o/n$. Extend by zero outside the grid support. Its adjoint takes
$n^2$ times the integral over that cube. Let $\rho_r$ be an even
smooth nonnegative convolution kernel of integral one, rescaled
from the unit ball to radius $r=n^{-1/3}$. In local coordinates set
$$
 R_r u=\sum_{\alpha\ \mathrm{charts}}
   \chi_\alpha\,\big(\rho_r * W_n(\chi_\alpha u)\big).
$$
The outer cutoff and the conversion back to sections are pointwise.
Both square partitions and the convolution contraction give
$\|R_r\|\le1$. Chirality commutes with $R_r$.

Let $I_n u$ be $n^2 u(o)$ transported from the cube center to each
point of the cube by the smooth connection. This is an isometry.
Omitting convolution changes the result from $I_n u$ by at most
$C n^{-1}\|u\|$ because all cutoff and frame changes across a
cube have that bound per unit column. A coordinate translation by
an integer number of cells changes a step function in norm by at
most that number times the norm of its forward difference. For a
fraction $s\in[0,1]$ of a cell, the square of the norm of the change
is exactly $s$ times the squared difference norm, by slicing the
cubes. Split a general translation by coordinates and use (4).
This proves
$$
 \begin{aligned}
 \|R_r u-I_n u\|_2
    &\le Cr(n\|D_Fu\|+\|u\|),\\
 \|R_r^*v-J_n v\|&\le C_v r,\qquad J_n v(o)=n^{-2}v(o/n)
 \end{aligned}                                                      \tag{5}
$$
for each fixed smooth section $v$ in the second line. There,
move convolution to $\chi_\alpha v$ and use its bounded first
derivatives, then use the square partition at the centers.

Write $\gamma^\mu\nabla_\mu$ in these charts for the smooth operator
at the corresponding reference, with no rough perturbation.
We next prove
$$
 \|\gamma^\mu\nabla_\mu R_r u-2nR_r D_Fu\|_2
               \le C_L(r+n^{-1}r^{-2})\|u\| .                         \tag{6}
$$
In particular there is no multiplicative $L$-dependent constant in
front of $n\|D_Fu\|$.

First, for a smooth chart column $v$ in a fixed inner support,
$$
 \left\|2nD_F^*W_n^*v-W_n^*(\gamma^\mu\nabla_\mu)^*v\right\|
                    \le C_L n^{-1}\|v\|_{H^2}.                       \tag{7}
$$
Here $H^2$ uses the $L^2$ norms of the derivatives through order
two. A local input or output of $W_n^*$ is converted at the
site. To verify (7), apply the shifted cell average to
$v(y+z/n)$. Taylor expansion under the integral has $L^2$
remainder at most $C |z|_1^2 n^{-2}\|v\|_{H^2}$ by the
translation isometry and the integral second derivative remainder.
For transport from $o+z$ back to $o$, in the same frame, the linear
term acting on $v$ is $-i z^\mu[A_\mu(o/n),v]/n$.
Changing $o/n$ to $y$ inside its cube in this term costs
$C|z|_1 n^{-2}\|v\|_2$. The transport remainder and its product
with the first Taylor term cost
$C |z|_1^2 n^{-2}\|v\|_{H^2}$, by the uniform second derivative bound at each edge
and telescoping the first derivatives through the preceding steps. These statements apply up to a fixed small multiple of
$n$ steps. The rest, including any change of chart not covered by
the margin, has exponentially small row and column bounds.
After using the adjoint moments in (3), the error from the
projection comparison costs at most $2 C_L n^{-1}\|v\|_2$.
This proves (7).

A cutoff on the outside of the cell average satisfies
$$
 \|\chi_{\alpha,n} W_n^* v - W_n^*(\chi_\alpha v)\|
                  \le C n^{-2}\|v\|_{H^1}.                            \tag{8}
$$
Here $\chi_{\alpha,n}$ is the sampled cutoff. Taylor expand the
cutoff at the cube center. Its linear term integrates to zero on
a constant. Subtract the cell mean of $v$ there and use
$\|v-\mathrm{mean}_{\rm cell}v\|_{2,\rm cell} \le C n^{-1}\|\partial v\|_{2,\rm cell}$, by rescaling the cube
Poincaré inequality. The quadratic remainder is bounded by
$C n^{-2}$. This centering matters since (8) on the left of (7)
is multiplied by $2n$.

Test against a smooth section $\psi$ with $\|\psi\|_2=1$.
For each chart take $v=\rho_r*(\chi_\alpha\psi)$.
Its norms through order $j=0,1,2$ are bounded by $C r^{-j}$
by the convolution derivative norms. Apply (8) and (7) to
$2nD_F^* R_r^*\psi$. The result up to $C_L n^{-1}r^{-2}$ is the
sum of the cell averages of
$(\gamma^\mu\nabla_\mu)^*(\chi_\alpha v)$.
Compare with $R_r^*(\gamma^\mu\nabla_\mu)^*\psi$ using (8) again.
This time the convolved column is
$\rho_r*(\chi_\alpha(\gamma^\mu\nabla_\mu)^*\psi)$,
of $H^1$ norm at most $C r^{-2}$ after moving the first derivative
off $\psi$ by integration by parts. Thus this use of (8) is also
within the stated bound.

For clarity, set $D=\gamma^\mu\nabla_\mu$ only in the following
commutator. The difference inside the chart averages is
$$
 [D^*,\chi_\alpha]\rho_r*(\chi_\alpha\psi)
 +\chi_\alpha [D^*,\rho_r*](\chi_\alpha\psi)
 +\chi_\alpha\rho_r*([D^*,\chi_\alpha]\psi).
$$
The middle term has norm at most $Cr$ since derivatives commute
with convolution and the connection difference on its support
is bounded by $Cr$. For the two outer terms write the kernel at
the output cell center $o/n$, the integration point in the cell
and the source point of $\psi$. Replace cutoff factors and first
derivatives at these three points by their values at the center.
Replace the frame identification from the source to the center by
smooth short parallel transport. Each error is bounded by
$C(r+n^{-1})$ times the positive convolution kernel followed by
the cell average. Their norms have the same bound by contraction.
All charts involved use translations of the same grid, and the
fixed support margins permit zero extension. The remaining common
kernel multiplies
$$
  2\sum_{\alpha\ \mathrm{charts}}\chi_\alpha[D^*,\chi_\alpha]
       =[D^*,1]=0
$$
at the center. This proves (6) by duality and density. No derivative
of a perturbed link, spectral subspace or conditional history entered.

## 3. The high and low tests

Use the two unperturbed trial spaces obtained by sampling the six
plus and two minus ground columns of
[Reference §3](overlap_magnetic_reference_dec28.md).
Their Gram matrices differ from the identity by at most $C/n$ by
the cell estimate on smooth products. Thus their dimensions are
six and two for large $n$. On unperturbed plus perpendicular to the
six samples, the smooth ground projection of $R_r u$ has norm
at most $Cr\|u\|$ by the second line of (5) and exact chirality.
The same holds on minus perpendicular to its two samples. Undo
the two frame maps and the reflection to read $R_r u$ as
[three smooth colors](MagneticGrid/SmoothTransfer.lean). Their
transition equations hold on the entire cover by construction.
By (5)–(6) and $n^{-1}r^{-2}=r$ the ground-subtracted norm and
Dirac norm satisfy
$$
 \begin{aligned}
 \|u\|-Cr(n\|D_Hu\|+\|u\|)
 &\le\|(1-P_{\rm ground})R_r u\|_2
 \le\|\gamma^\mu\nabla_\mu R_r u\|_2\\
 &\le 2n\|D_Hu\|+C_L r\|u\| .
 \end{aligned}
$$
The middle inequality uses $\sqrt{4\pi}\ge1$ in Reference (1).
Enlarge $C,C_L$ simultaneously for the two complements. These
give [smoothTest](MagneticGrid/SmoothTransfer.lean)
with loss parameters $Cr,C_Lr$. Increase the delay so that
$Cr\le1$, $(C+C_L)r\le1/2$. It follows that
$$
       \|D_Hu\|\ge\frac1{6n}\|u\|.                                     \tag{9}
$$
Here $H$ denotes the unperturbed projection. On either unperturbed
trial space the Taylor estimate of Band (3) on the individual null
columns and the Gram lower bound give
$$
       \|D_Hu\|\le C_L n^{-2}\|u\|.                                  \tag{10}
$$
Indeed on a word of length $\ell$, the one-step error on the
unscaled smooth column is at most $2C/n^2$ in either direction.
The error in transporting each first derivative one step is at most
$C/n$. Adding a step to the front costs at most $(2+\ell)C/n^2$
in the expansion through first order. Induction gives total error
at most $2C\ell^2/n^2$ for every signed path. Use (3) and take
the $\ell^2$ norm after multiplying the samples by $n^{-2}$.
The $\sqrt{n^4}$ cancels this sampling factor. See
[PathTaylor](MagneticGrid/PathTaylor.lean),
[SampledWord](MagneticGrid/SampledWord.lean) and
[TrialDelay](MagneticGrid/TrialDelay.lean).

For the actual count take the *word* at zero perturbation in
the trial bound (10). The Taylor argument just given applies
before any projection comparison. By [Orbits §5](overlap_magnetic_orbits_dec28.md)
the perturbed $D_F$ itself obeys the complementary lower bound
of (9) and its upper ratio on either trial space is at most
$t/n$ with $t\le1/1024$. The two charged tests in
[Opposite §§1–3](overlap_magnetic_opposite_dec28.md) then yield
$$
 \|(1-F)w\|\ge\frac{\epsilon}{96n}\|w\|
             \quad(P_- w=w).                                         \tag{11}
$$

## 4. Counting by two injections

In this paragraph let $c=1/(6n)$ and $\varepsilon=t/n$.
Then $2\varepsilon<c$ and $\varepsilon\le1/2$. Take $u$
in the plus complement of the six trials and $v$ in the minus
trial space. If $F(u+v)=0$, then by (1) and the bounds above,
$$
 \begin{aligned}
 c\|u\|&\le\|Fu\|=\|Fv\|\le\|v\|,\\
 \|v\|^2&=\langle(1-F)v,u+v\rangle
           \le\varepsilon\|v\|(\|u\|+\|v\|).
 \end{aligned}
$$
The second pairing is real by the equality. If $\|v\|\ne0$,
it gives $\|v\|\le2\varepsilon\|u\|$. The first inequality
forces $u=v=0$ in either case. This injects a space of dimension
$6n^4-6+2$ into $\operatorname{ran}F$.
Exchange the two chiralities and $F,1-F$ to inject a space
of dimension $6n^4-2+6$ into $\operatorname{ran}(1-F)$.
The dimensions sum to $12n^4$. Therefore
$$
             \operatorname{rank}_{\mathbb C}F=6n^4-4 .                \tag{12}
$$
See [ColumnRank](MagneticGrid/ColumnRank.lean) and
[BandCount](MagneticGrid/BandCount.lean).

Now use $c=\epsilon/(96n)$. For $v\in\operatorname{ran}F$
write $u=P_+v$, $w=P_-v$. By (11),
$$
 c\|w\|\le\|(1-F)w\|=\|(1-F)u\|\le\|u\|,\qquad
                 (c/2)\|v\|\le\|u\|.
$$
Thus $P_+$ is injective there. Its range has orthogonal
complement $E=\operatorname{ran}P_+\cap\ker F$ inside plus,
since $\langle u,P_+v\rangle=\langle u,v\rangle$ for every plus $u$.
Equation (12) gives $\dim_{\mathbb C} E=4$. For $u=P_+v$,
$$
       \|u\|^2=\langle u,v\rangle=\langle Fu,v\rangle
                       \le\|Fu\|\|v\|.
$$
Hence $\|Fu\|\ge(c/2)\|u\|$ on plus perpendicular to $E$.
Together with (1) and (11) this gives
$$
 \ker D_F=E,\qquad
 \|D_Fu\|\ge\frac{\epsilon}{192n}\|u\| \quad(u\perp E).                   \tag{13}
$$
This is [the finite projection argument](MagneticGrid/FourMissing.lean).
It uses the unperturbed samples and the perturbed opposite bound,
without an index input.

## 5. Which continuum columns are read

The [finite pair estimate](overlap_magnetic_scalar_dec28.md) uses no
continuum eigenframe. One can also recover the four perturbed
continuum columns and convergence of samples without an index.
Take any sequence of these grids with $n\to\infty$ at fixed $L$.
Choose four orthonormal columns of $E$ on each. For each column $u$,
(4) bounds the $L^2$ change of every local step function under
translation by $t$ by $C(|t|+1/n)$ as in (5).
On the fixed chart support this gives strong subsequential
compactness. Indeed averaging on cubes of fixed side $\eta$ gives
finite-dimensional approximants with norm error at most
$C(\eta+1/n)$ by Jensen's inequality and the translation bound.
Use a diagonal subsequence for $\eta$ decreasing to zero, the
finite charts and all four columns. Equivalently the four $I_n u$
converge strongly by the pointwise reconstruction used for (5).
Their limits are orthonormal. By (5)–(6) the smooth reconstructions
converge to the same limits with Dirac images tending to zero.
Testing by a smooth section gives the distributional Dirac equation.

For completeness each such weak solution is smooth. In an inner
chart multiply by a compact cutoff. The free Dirac derivative
of this product is a sum of smooth bounded coefficients times the
original solution on a larger inner chart. For $L^2$ input this
gives $H^1$ by the Fourier identity
$\|i\gamma^\mu p_\mu w\|^2=|p|^2\|w\|^2$. At the next order
multiply both sides by the same Sobolev weight and use the product
rule on the right with a larger cutoff. Induction on nested charts
gives every integer order and hence smoothness.

Five orthonormal smooth zero sections would give five samples with
Gram lower bound $1/2$ and Dirac norm ratio at most $C_L/n^2$
by Band (3). Their span would meet $E^\perp$ nontrivially, against
(13). The continuum zero space thus has dimension four, entirely
plus. Fix an orthonormal paired frame $v$ there, using the
antiunitary of [Reference §2](overlap_magnetic_reference_dec28.md).
By (13), the projection $P_E$ satisfies
$$
     \|(1-P_E)J_n v\|\le C_L/n,\qquad
        \|(P_EJ_n v)^*(P_EJ_n v)-1\|\le C_L/n.
$$
Normalize the four projected columns by the positive inverse square
root of this Gram matrix. This commutes with the pair structure and
changes their norm by at most $C_L/n$. The resulting paired frame
$E_n$ satisfies $\|E_n-J_n v\|\le C_L/n$ uniformly on the patch
and in $N$. In particular the matrix of any fixed smooth scalar
profile $f$ converges with error bounded by $C_{L,f}/n$ to
$\int v^* f v$ by the two column errors and the cell quadrature.
Only existence of the fixed continuum frame used a subsequence.
The estimate itself holds on every sufficiently large grid.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
