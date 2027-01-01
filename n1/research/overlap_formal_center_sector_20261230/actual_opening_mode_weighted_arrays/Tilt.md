# A mode-weighted small-set inequality on the actual link law

This estimate is for a single small exceptional **target at each link**.
All links may be tested, including with targets depending arbitrarily
on the rest of the field. There is no minimum number of repetitions
and there is no pressure error. The price is a local inverse radius
and a count of competitors. The density on the right includes the
unknown deletion itself. The last section shows exactly when this
cost can be absorbed.

## 1. Weights and geometry

Use [the conventions and immutable inputs](README.md). O denotes
`actual_higher_saturation_budget/Opening.md`, Q the
`first_quartet_integral` packet, and P the preceding
`actual_opening_complement_coverage/Payment.md`. We work on the
untwisted $B=0$ four-AP lattice. Write $g=g_0$ for the corrected
product of face weights, $d\mu_0=g\,dU$, $dU$ probability product Haar,
$s=\sigma_1=\sigma_2$,
$c_0=s^2 H_2$ and $H_1=sH_2$ in O (O1)'s notation, with **one**
oriented Majorana. For $0<w<1/4$ put
$$
 r(U)=g(U)\mathbf1_{s\le w} w^2 H_2(U),\qquad
 p(U)=g(U)c_0(U)+r(U),\qquad
 B_2=\int r\,dU,\qquad \int p\,dU=z_0+B_2 .                       \tag{M1}
$$
These weights are extended by zero off the gauge support.
The line estimates start in
$\mathcal D_w=\{s\le w,\ gH_2>0,\ \nu=0\}$.
We keep the entire integral in (M1), including nonminimal index.
An index with $|\nu|\ge4$ can contribute to $B_2$.

In Q/local (L1) let $F$ be the **square** restriction of
$Q_+=(1+\Gamma)/2$ from the Wilson-positive space to the
positive chirality space. Choose the lowest right quaternionic
line $S$ and the matched left line $T$, including a choice at
ties, and let $G$ be the residual hard block. Then
$H_2=|\det_{\mathbb C}G|$, $c_0=|\det_{\mathbb C}F|$.
One quaternionic singular value contributes its square.
These identities follow from the complementary principal planes
in Q, with no vacuum quotient. Each positive link is one mark $e$.
Set
$$
 K_e(x)=e^{-\kappa d(x,e)},\quad
 a_e=\|K_e S\|_{\rm HS},\quad b_e=\|K_e T\|_{\rm HS},\quad
 R_e=1+\sqrt\beta+\|G^{-1}K_e\|_{\rm HS}+\|K_eG^{-1}\|_{\rm HS}.
$$
Use complex Hilbert–Schmidt norms and projections for spaces.
The inverses are extended by zero, $\kappa$ is fixed small, and
$\sum_e(a_e^2+b_e^2)\le C$. As in Q, equilibrium of the two
local masses is **not** assumed.

Initially require all six incident plaquettes in a fixed compact
inner collar of positivity. The deformation collar may be slightly
larger, inside the admissibility region. On this set first and
second link derivatives of $\log g$ are bounded by $C(1+\beta)$.
For the extension to any starter with $g>0$, add $1/r_e$ to
$R_e$, where a Borel dyadic radius $r_e\le1$ keeps all six
plaquettes in the positive region for every unit Lie axis and
bounds all the second derivatives on these radial paths by
$r_e^{-2}$, as in Q/averages §2. Local smoothness and compactness
of unit directions give such a radius. Set
$$
 d_e^*=\frac{a_e}{a_e+b_e}\frac{\sqrt\beta}{R_e},\qquad
 \lambda_e=c_* d_e^*/\sqrt\beta,\qquad \beta\ge1.                  \tag{M2}
$$
Here $c_*>0$ is a small fixed number. We use the full three
dimensional ball of link translations. Left multiplication
$U_e\mapsto hU_e$ is equivalent on a ray to the right translation
by the conjugated unit axis, with exactly the same bounds of
Q/local (L4)–(L5). Use $h=\exp(-it n\cdot\sigma/2)$,
$|n|=1$, $0\le t\le c_*/\sqrt\beta$, and denote this fixed-ball
Haar probability by $\pi_\beta(dh)$. In these coordinates the
radial density before normalization is comparable to $t^2$ with
uniform spherical directions.

## 2. Every small displacement leaves a visible band

Use initial parallel frames on a ray. Q/local (L4)–(L5) gives
the exact factorization
$$
 F_t=\begin{pmatrix}1&B_t G_t^{-1}\\0&1\end{pmatrix}
      \begin{pmatrix}Y_t&0\\0&G_t\end{pmatrix}
      \begin{pmatrix}1&0\\G_t^{-1}C_t&1\end{pmatrix},               \tag{M3}
$$
where $Y_t$ is the quaternionic Schur column. Denote its norm by
$y$, with no lower bound. For $t\le\lambda_e$ the two triangular
errors have Hilbert–Schmidt norms at most
$C t R_e(b_e+a_e)\le C c_* a_e$, by the two $K_e$ factors and
bounded rank at the line. Both inverse errors obey the same
bound. The hard diagonal error
$\|G_tG^{-1}-1\|_{\rm tr}\le C tR_e$ uses trace norm. In particular
$|\det_{\mathbb C}G_t|\ge c H_2(U)$ by the trace logarithm.

At $U'=h_e U$ the product $H_2(U')$ is the product of all but
the smallest two complex singular slots of $F_t$. It is at least
$|\det_{\mathbb C}G_t|$ by the exterior-power norm of the
compression. Also $c_0(U')=y^2 |\det_{\mathbb C}G_t|$ by (M3).
If $s'>w$ then $c_0(U')\ge w^2 H_2(U')$. Thus
$$
         p(U')\ge c\, g(U') H_2(U)\max(w^2,y^2).                    \tag{M4}
$$
The term $r$ is essential when $y=0$.

Choose $J=\lceil\log_2(2/w)\rceil$, since $y\le2$ by (M3),
$\|F_t\|\le1$ and smallness of the two outer errors.
Use the following window for each bin. At each endpoint all
windows are computed, whether or not the bin produced it.

| Bin | Endpoint window $I_l$ | Starter hard window $I_l^+$ |
|---|---|---|
| $l=0$, $0\le y\le w$ | $[0,2w]$ | $[0,4w]$ |
| $1\le l\le J$, $2^{l-1}w<y\le2^l w$ | $[2^{l-2}w,2^{l+1}w]$ | $[2^{l-3}w,2^{l+2}w]$ |

Let $P_l'$ be the right singular projection of the actual endpoint
restriction on $I_l$ and $P_l^g$ that of $G$ on $I_l^+$ in the
original physical space. Write
$$
 X_{f,l}=\|K_f P_l'\|_{\rm HS}^2,\qquad
 Y_{f,l}=\|K_f P_l^g\|_{\rm HS}^2.
$$
We will use
$$
 \begin{aligned}
 X_{e,l}&\ge c_0' a_e^2 &&\text{in the producing bin},\\
 X_{f,l}&\le2Y_{f,l}+2E_{f,l},\qquad
             \sum_f E_{f,l}\le C &&\text{in every bin}.            \tag{M5}
 \end{aligned}
$$
Here $c_0'>0$ is a numerical constant, unrelated to the vacuum.

**Proof.** For $A$ the Hermitian dilation of the middle matrix
of (M3) and $B$ that of $F_t$, we have $B=XAX^\dagger$ where
$X$ is the block diagonal of the first triangular factor and
the adjoint of the last. Use orthonormal eigenbases $Au=\alpha u$,
$Bv=\gamma v$. The identity from O §3 is
$$
 (\gamma-\alpha)\langle u,v\rangle
 =\gamma\langle u,(1-X^{-1})v\rangle
    +\alpha\langle u,(X^\dagger-1)v\rangle .
$$
Restrict $u$ to the soft dilation (so $|\alpha|=y$), and $v$
to $|\gamma|\notin I_l$ in the producing bin. Both ratios to
the difference have absolute value at most two, including
$y=0$. Sum squares to get
$\|(1-\widetilde P_l') S\|_{\rm HS}\le C c_* a_e$ in the initial
frame, by splitting the absolute spectral projections into
left and right parts. Importantly $G_t$ was left **inside** the
reference dilation at this step. Using $G$ here would have
cost an error of order $c_*$ without the factor $a_e$.
For the parallel transport $W$ of Q, $\|K_e W S\|_{\rm HS}\ge c a_e$
by (L4). Subtract the discarded projection after transport.
This proves the first line for small fixed $c_*$.

Now include $\operatorname{diag}(1,G_tG^{-1})$ in the left
factor and use the middle matrix $\operatorname{diag}(Y_t,G)$.
This time an $O(1)$ squared error suffices. Take $|\gamma|\in I_l$
and $|\alpha|\notin I_l^+$. The same ratios are bounded by two.
The resulting Hilbert–Schmidt leakage remains bounded upon
discarding the reference soft line of complex rank two, and upon
transporting back since $\|W-1\|_{\rm HS}\le Ct$ by Q/local.
This proves $\|(1-P_l^g)P_l'\|_{\rm HS}^2\le C$ for every bin.
Take $E_{f,l}=\|K_f(1-P_l^g)P_l'\|_{\rm HS}^2$, split at $P_l^g$
and use $\sum_f K_f^2\le CI$ to obtain (M5). No assumption on
simple singular values, a next gap, an opening derivative or the
absence of crossings was made. The factor-of-two enlargement
is used at **both** ends of the positive windows.

## 3. Competitor budget

Use the following starter quantities and an arbitrary deterministic
$M\ge0$.
$$
 D_{e,l}=\sum_{f:Y_{f,l}\ge c'_0 a_e^2/4}Y_{f,l},\qquad
 D_e^*=\max_{0\le l\le J}(1+l)^2 4^{-l}D_{e,l}.                    \tag{M6}
$$
This is an additional test, distinct from O's. It includes the
low bin all the way to zero and allows more competitors at
higher scales. Fix a sufficiently large $C_1$. At an endpoint
compute
$$
 T_{e,l}=\sum_{f:X_{f,l}\ge X_{e,l}}X_{f,l},\qquad
 b'_e=\sum_l4^{-l}X_{e,l}
      \mathbf1_{\{T_{e,l}\le C_1(1+M)4^l/(1+l)^2\}} .
$$
Set these endpoint weights to zero off the positive index-zero
region (positivity here is of $g$, independent of $c_0$).
They are Borel by spectral calculus.
For any bin the sum of terms whose upper cumulative mass is at
most its cap is at most that cap, including at ties. Thus
$\sum b'_e\le C(1+M)$. By (M5), in the producing bin any
$f$ counted in $T_{e,l}$ with $Y_{f,l}<c'_0 a_e^2/4$ has
$X_{f,l}\le4E_{f,l}$. Therefore $T_{e,l}\le 2D_{e,l}+C$.
Since $4^l/(1+l)^2\ge1$, for $D_e^*\le M$ this entry passes
the cap. By (M4), $4^{-l}\max(w^2,y^2)\ge w^2/4$ in that
bin, and
$$
 b'_e(U')p(U')\ \ge\
                 c\,a_e^2 w^2 H_2(U) g(U') .                      \tag{M7}
$$
This holds on every ray out to $\lambda_e$. No uniform estimate
of the unfiltered competitor count is used.

## 4. Reverse occupancy and actual weighted mass

Let $\mathcal A_e$ be Borel events with
$$
    \sup_{e,U'}\pi_\beta\{h:h_e^{-1}U'\in\mathcal A_e\}
                     \le q.                                       \tag{M8}
$$
Thus $q=1$ always works. We can restrict any event further,
including by a data-dependent choice of marks. Let
$F_e=\|\nabla_e\log g\|$ in the raw angle units of §1.
On the positive allowed set define
$$
 A(U)=\sum_{e:\ U\in\mathcal A_e,\ D_e^*\le M}
        a_e^2 (d_e^*)^3 \exp(c\,d_e^* F_e/\sqrt\beta),              \tag{M9}
$$
using only allowed marks, and extend by zero outside
$\mathcal D_w$. With the variable-radius addition all positive
links can be used. Then
$$
       \boxed{\displaystyle\int A r\,dU\le C q(1+M)(z_0+B_2).}     \tag{M10}
$$
Constants are independent of the array size, number of choices,
$w,N,\beta$ and $M$.

For fixed $U,e$ integrate (M7) on $t\in[\lambda_e/2,\lambda_e]$
and directions of cosine at least $1/2$ with the gauge gradient
(any cap if zero). This costs a fraction at least $c(d_e^*)^3$
of $\pi_\beta$. Taylor's formula gives
$g(U')/g(U)\ge c\exp(c\,d_e^* F_e/\sqrt\beta)$ there.
Thus $A r$ is at most a constant times
$$
 \sum_e\int \mathbf1_{\mathcal A_e}(U)b'_e(h_e U)p(h_e U)
                                                    d\pi_\beta(h).
$$
After integration against product Haar change variables for
each fixed $h,e$. The inverse indicator integrates to at most
$q$ by (M8), with $b'_e(U')p(U')$ fixed. Sum the cap in §3
and use (M1). This proves (M10). There is no conditional
independence under the tilted measure and no discarded hard
Pfaffian factor. The product-space integrands after extending
the cap by zero are bounded and Borel at fixed cutoff. The
possibly unbounded score times $r$ is integrable by the same
pointwise domination.

## 5. Removing the artificial balance cutoff

For a Borel field-selected set of allowed marks $I$
write $m_I=\sum_{e\in I}a_e^2$. Assume on those marks
$R_e\le L\sqrt\beta$, $D_e^*\le M$, $U\in\mathcal A_e$.
Take $L>0$ and $H\ge0$. There is no hypothesis on the left mass. For $u>0$, marks with
$a_e<u b_e$ carry at most $C u^2$. Taking
$u=c\sqrt{m_I}$ with a small fixed constant leaves at least half
the mass, with $d_e^*\ge c\sqrt{m_I}/L$ there since $m_I\le C$.
Write $F_I=\min_{e\in I}F_e$ (zero for empty $I$).
Equation (M10) therefore implies
$$
 \int_{\mathcal D_w} m_I^{5/2}
         \exp(c\sqrt{m_I} F_I/(L\sqrt\beta))\,r\,dU
             \le C L^3 q(1+M)(z_0+B_2).                            \tag{M11}
$$
In particular the subset $E\subset\mathcal D_w$ where
$m_I\ge b>0$ and $F_I\ge H\sqrt\beta$ costs
$$
 \mathcal L_1(E)\le\mathcal L_2(E)\le
 \alpha(z_0+B_2),\qquad
 \alpha=C L^3 q(1+M)b^{-5/2}e^{-c\sqrt b H/L}.                     \tag{M12}
$$
Here $\mathcal L_j(E)=\int_E w^j H_j\mathbf1_{s\le w}\,d\mu_0$.
This also controls an actual right-line site mass concentrated
at marked origins. For one outgoing link per such site, $K_e=1$
at that origin. Spatially spread or unmatched left lines are
allowed. No assumption on their pointwise ratios entered (M11).

## 6. The corrected residual

For any finite or countable union $E$ of these sets with summed
$\alpha<1$, put $R=\mathcal L_2(E^c)$. The estimate implies
$$
 (1-\alpha)B_2\le R+\alpha z_0,\qquad
 \mathcal L_1(\text{all})^2\le z_0 B_2.                             \tag{M13}
$$
The latter is Cauchy–Schwarz with $H_1^2=c_0 H_2$.
For a uniform statement keep $\alpha\le 1-\delta$ with fixed
$\delta>0$. Thus a proof of $R\le C z_0$ suffices for both deletions.
Even without that proof, along any sequence where $B_2/z_0$
diverges, the limiting upper fraction of this union in the
low second-deletion law is at most $\alpha$. All the inequalities
preceding this interpretation were undivided. [Applications](Applications.md)
specifies link events with $q$ small or large $H$, and a
competition-free option on fixed arrays. This strictly narrows
the set to test in P (P9) under the stated thresholds. It does
not control the residual integral on its own.
