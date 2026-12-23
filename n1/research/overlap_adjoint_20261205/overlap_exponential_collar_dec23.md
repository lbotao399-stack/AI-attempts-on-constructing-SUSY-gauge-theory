# Exponential inverse margin estimates in the interacting Majorana law

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap E10.1, E07 at C14 and D02. Li Botao, operator.
OpenAI Codex GPT-6 /root, 23 December 2026 UTC.
Use the [original vacuum and bare conventions](overlap_collar_energy_target_dec23.md)
and the [geometric replacement (1)](overlap_energy_replacement_dec23.md).
We work throughout with the same $N^4=V$ sites and $\beta/\log N$
in a fixed compact positive interval.

## 1. Arbitrary simultaneous face tests

For every fixed $0<\tau<s_*$ there exist $c,c',\lambda>0$
depending on the threshold, independent of the cutoff, such that
for every list $F$ of distinct positive faces and all large $N$
$$
 \boxed{\displaystyle
 e^{-\lambda\beta}\le m\le1\quad\Longrightarrow\quad
 \mathbb E_m
   \prod_{f\in F\ {\rm faces}}
      \left(\mathbf1_{\{E_f\ge\tau\}}\exp(c/s_f)\right)
                     \le \exp(-c'\beta |F|).}                      \tag{1}
$$
In particular the lower endpoint may be a fixed negative power of
$N$ with a sufficiently small positive exponent. The constants
are not optimized. There is no claim here that the power reaches
a fixed prescribed physical mass on the calibrated sequence.

There is an estimate also at $m=0$. Put
$\ell=1+\log\beta$ and $\kappa=1/100000$. Set
$v=\max(m,e^{-\lambda\beta})$. Let $p_m^{[r]}$ delete the least
$r$ complex singular values in the product for $p_m$, retaining
a square root on every remaining factor, $0\le r\le12V$.
Then for $0\le m\le1$
$$
 \boxed{\displaystyle
 \frac1{Z_m}\int p_m^{[r]}
    \exp\left[c_2\sum_{\substack{f:E_f\ge\tau\\\mathrm{faces}}}
                           (\beta+s_f^{-1})\right]d\mu_\beta
  \le
  \exp\left[\frac{r\lambda\beta}{2}
           +\log(Z_v/Z_m)+6V e^{-c_3\beta}\right],}                \tag{2}
$$
where $c_2,c_3>0$ and
$0\le\log(Z_v/Z_m)\le C_\lambda V\ell^2\beta^{-2-\kappa}$.
Consequently for each face uniformly at all masses,
$$
 \boxed{\begin{aligned}
 \mathbb P_m(E_f\ge\tau)&\le C_\tau\ell^2\beta^{-3-\kappa},\\
 \mathbb E_m[\mathbf1_{\{E_f\ge\tau\}}/s_f]
                 &\le C_\tau\ell^2\beta^{-2-\kappa}.
 \end{aligned}}                                                     \tag{3}
$$
The fixed observation is at a prescribed location, with no
exception for a large connected component. Equation (3) does not
assert (1) at zero mass.

## 2. Comparison through different gauge components

Let $U,Y$ be the two fields of geometric replacement (1),
$k=|M|$. Write $Z$ temporarily for a field in a product of real
coordinate boxes about $Y$ on the resampled links, fixing the
exterior. Choose all boxes so every point satisfies
$$
       E_M(Z)\le(5/8)E_M(U),\qquad E_p(Z)\le s_*/2
                                      \quad(p\in I(M)).           \tag{4}
$$
This is possible at fixed half-width $a_\tau>0$, since there
are at most $6k$ incident faces, their deficits have a uniform
Lipschitz constant per side and $E_M(U)\ge c_\tau k$.
The angular displacement from $U$ may be large. The comparison
we need is
$$
          p_m(U)\le \exp(C_\tau k t)
                    \int_{\rm boxes}p_m(Z)\,dZ_M,
      \qquad 0<m\le1,\quad t=1+\log(1/m),                          \tag{5}
$$
using probability Haar. In particular the price contains **one**
power of $t$. A pointwise singular-value product bound would
in general cost two.

Here is the extension of [the frozen rational replacement §§2–4](overlap_real_fillings_dec20.md),
blob **3d5bb195fb606c4637505ae55b9c0adeb7c675cd**.
Only bounds at the endpoint $U$ and the box points $Z$ are needed.
On each link use as origin a midpoint of a shortest group geodesic
between $U_e$ and $Y_e$, including an arbitrary choice at antipodes.
In stereographic coordinates $y$ about that origin, the multiplier
is $[(1-|y|^2)1+2\mathrm i y^i\sigma_i]/(1+|y|^2)$, using the
three Pauli matrices and Euclidean length. Its angle is
$2\arctan |y|$. Both coordinates have norm at most one,
and the box coordinates have norm at most two. Normalized Haar
density $4/[\pi^2(1+|y|^2)^3]$ has a positive uniform lower bound.

For even $L$ use
$$
 S_L(h)=\frac{(8+h)^L-(8-h)^L}{(8+h)^L+(8-h)^L},\quad
 D_{m,L}=\tfrac12(1+m)+\tfrac12(1-m)\Gamma S_L(H),\quad
 A(Z)=D_{m,L}(Z)+D_m(U)-D_{m,L}(U).
$$
On rectangles with real segments $[1/4,14]$, $[-14,-1/4]$
and imaginary segments $[-1,1]$, the sign approximation error
is bounded by $C\rho^L$ on the contours with $0<\rho<1$.
Indeed the ratio $(8-h)/(8+h)$ has modulus strictly below
one on the positive contour, and use its reciprocal on the
negative contour. Both spectra are inside the contours with
fixed gap by the [November bounds](overlap_collar_energy_target_dec23.md).
The resolvent difference has rank at most $24k$ by the Wilson
stencil and bounded operator norm there. Contour integration
therefore gives
$$
                \|A(Z)-D_m(Z)\|_1\le C k\rho^L
$$
in trace norm. No interpolation of the sign between the fields
has occurred. Choose $L$ least even positive with $\rho^L\le m$
(and at least two), so $L\le C t$. By the circle identity and
$|\det(1+B)|\le\exp(\|B\|_1)$ this gives
$|\det A(Z)|^{1/2}\le e^{Ck}p_m(Z)$.

For clarity, the polynomial estimate includes the auxiliary
denominator. For the [imaginary poles and residues §1](overlap_site_quotient_dec19.md)
use $t_j=8\tan((j+1/2)\pi/L)$, $-L/2\le j<L/2$,
and set
$$
 B(y)=\prod_{e\in M\ {\rm links}}(1+|y_e|^2)^{48L}
            \prod_{j\ {\rm poles}}\det(H(y)-\mathrm i t_j).
$$
By [the Schur determinant (4)](overlap_real_fillings_dec20.md)
$B(y)\det A(y)$ has degree at most $96 L$ in each coordinate:
at most $24L$ rows per link contain the adjoint transport with
denominator $(1+|y_e|^2)^2$ and numerator degree four.
Changing the constant origin of each link preserves these degrees,
including reversed hops. The ratio $|B(Z)/B(U)|$ is bounded by
$e^{C k L}$. Each relative pole block differs from identity by rank
at most $24k$ and bounded norm by the **two endpoint** gaps.
The remaining coordinate factors are between one and five before
taking powers.

On an interval of half-width $a_\tau$ the mean of log distance
to a complex root is at least $\log a_\tau-1$, by projecting the
root onto the line and minimizing at the center. For roots of
modulus above six, ratios of the target distance to all interval
distances are bounded by two. For all other roots the target
distance is at most seven. Factoring a one-variable slice and
applying Jensen thus bounds its square-root modulus at the target
by $e^{C_\tau L}$ times its average square-root modulus on the
interval. Zero slices already satisfy the inequality. Use this in
all $3k$ coordinates, then the ratio of the auxiliary denominators,
the estimate on $\det A(Z)$ and the Haar lower bound. Since
$A(U)=D_m(U)$ this proves (5). The polynomial may be evaluated
between components without a spectral assertion there.

## 3. Original normalized integral

For a mask $M$ put
$$
 S_M=\beta E_M+\sum_{p\in I(M)\ {\rm faces}}\log(w(1)/w(U_p)),
           \qquad J_m=\int p_m(Z)e^{-S_M(Z)}\,dZ_M .
$$
The log costs are nonnegative by Cauchy–Schwarz in the convolution.
They are at least $c_4/s_p-C$ by the
[angular formula (1)](overlap_collar_rotations_dec20.md) and
compactness off that collar, and bounded above at $E_p\le s_*/2$.
For any subset $G\subset I(M)$ use (4) and (5) with $c<c_4$:
$$
 \begin{aligned}
 p_m(U)e^{-S_M(U)}\prod_{p\in G\ {\rm faces}}\exp(c/s_p)
   &\le J_m\exp\left[-(3/8)\beta E_M(U)+C_\tau k t\right]\\
   &\le J_m e^{-\gamma\beta k}.                                    \tag{6}
 \end{aligned}
$$
Choose $\lambda$ small enough and then $\beta$ large so that
$C_\tau(1+\lambda\beta)\le(3/16)c_\tau\beta$,
using $c_\tau$ of geometric replacement (1). This gives some
$\gamma>0$. The constant factor per incident face absorbed in $S_M$
is the same on the two sides. In (6) a zero exterior gauge density
contributes zero to the original integral. No conditioning on
the probability of the selected set or its shape is used.

For nonempty $F$ choose one specified face in it. On its event of
deficit at least $\tau$, sum (6) over the list for this face, with
$G=F\cap I(M)$. Use only masks touching this face. This sum of
right sides dominates the integrand pointwise, since one mask
suffices. The remaining face factors are unchanged on its exterior.
Integrating in $U_M$ now costs one. Integrating $J_m$ against the
exterior factors exactly restores the original measure with the
tests $F\setminus I(M)$, including the same denominator. There is
no measurability requirement on a choice of gauge or filling in
this argument. By induction on $|F|$ the result is at most
$$
 e^{-c'\beta |F|}
 \sum_{k\ge1\ {\rm sizes}}\exp(C_\tau k-\gamma\beta k+6c'\beta k)
                         \le e^{-c'\beta |F|}.
$$
Choose $6c'\le\gamma/2$ and then $\beta$ sufficiently large.
This proves (1) for arbitrary locations and simultaneous masks.

For (2), the original circle formula gives pointwise
$p_m^{[r]}\le v^{-r/2}p_v$. It holds also on exact kernels, by
multiplying the undeleted factors first. Choose
$0<c_2\le\min(c,c'/2)$. Bound the exponential in (2) by the
product over all faces of
$1+\mathbf1_{\{E_f\ge\tau\}}e^{c_2\beta+c/s_f}$.
Expanding and using (1) under $\mathbb P_v$ gives at most
$(1+e^{-c'\beta/2})^{6V}$ there. This proves (2).
If $m<v$, apply [the pressure estimate (2)](overlap_scale_pressure_dec22.md),
blob **6bcb68896687e1d882c454ce7c9a367022818555**, at
$v\le N^{-\lambda\inf(\beta/\log N)}$ and use $Z_m\ge Z_0$.
For $m=v$ the log ratio is zero. Jensen at $r=0$ and translation
within each orientation prove (3), since a change of temporal seam
is a unitary sign conjugation and each orientation has $V$ faces.
In particular the pressure price in (2) is divided by the actual
volume only in this spatial-mean calculation.

## 4. Consequences for the separate gauge terms

Use $X_{e,i}$ from [the six-face force §1](overlap_collar_force_dec20.md),
left multiplication by $\exp(tT_i)$, $T_i=-\mathrm i\sigma_i/2$.
For the convolution contribution to the action on a positive link
$e$ let
$$
 B_e=\sum_{f\ni e\ {\rm incident\ faces}}\log(w(1)/w(U_f)).
$$
For any fixed ordered mixed derivative of degree $j\ge1$ of $B_e$
in unit directions, and any finite $p\ge1$, the estimate on the
mass interval in (1) is
$$
 \begin{aligned}
 \mathbb E_m[\mathbf1_{\{\exists f\ni e:E_f\ge\tau\}}
                        |X_1\cdots X_j B_e|^p]
                  &\le C_{\tau,j,p} e^{-c_5\beta},\\
 \mathbb E_m|X_1\cdots X_j B_e|^p &\le C_{\tau,j,p}.                \tag{7}
 \end{aligned}
$$
Indeed the angular formula bounds each single-face derivative by
$C_j(1+s_f^{-j-1})$ in the boundary region, since the angle is
smooth there with bounded derivatives. Elsewhere use compactness
and smoothness. All powers on a rough face are dominated by
$C_{p,j}\exp(c/s_f)$, and on other faces use a constant and (1)
for the rough witness. The physical bare first convolution force
therefore has a uniform moment of every fixed degree before
multiplication by $g^2$, and so does its ordered derivative.
When $m\ge e^{-o(\beta)}$ in the sense $\log(1/m)/\beta\to0$,
(1) applies eventually for **every** fixed threshold. The first
derivative then goes to zero in every fixed $L^p$, since it is
zero at identity. The bounds (7) give no high moment at $m=0$.
An integral of the total derivative is nowhere substituted for (7).

Signed by OpenAI Codex GPT-6 /root under Li Botao.
