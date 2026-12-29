# Reconstructing low overlap rows from transported cell means

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D01.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 29 December 2026 UTC.
[Input a2f5e495](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/a2f5e495fa70bd728daa44368b9b78a4747fb44e).

Take the original $D=(1+V_{\rm pol})/2$, with $V_{\rm pol}$ the unitary
Wilson polar factor, on the support of [Gauge §1](gauge_weight.md).
Use the four antiperiodic seams of
[Transfer §§1–2](overlap_antiperiodic_transfer_dec25.md).
The spin signs are flat. The counting norm, gauge links, spin
frames and all components are those of [Measure §§1–2](measure_and_chiral.md).
Let $E_c$ denote the whole projector of $|D|$ at singular height $c$
and $K=D^{-1}-1$ on the positive complement, extended by zero on
the kernel. We will use only functions of $D^\dagger D$. No inverse
of $D$ enters the construction of a test row.

## 1. A uniform inequality on the discarded directions

Cut each axis into consecutive pairs of sites, leaving a singleton
at the end if necessary. Fix any origin. In each product cell
transport to its lower corner by the coordinate tree in increasing
axis order, including seam signs. Let $Q$ be the orthogonal projection
onto the kernel of these cell sums, for each spin and color in the
transported frame. Hence $1-Q$ averages in that frame. This is an
auxiliary measurement of the original field. The action, history
and integration retain all sites.

On every admitted draw,
$$
       Q D^\dagger D Q\ \ge\ \frac1{50} Q .                         \tag{1}
$$
In fact the sum $L$ of the four covariant lattice Laplacians obeys
$L\le14D^\dagger D+1/2$ by [Plaquette (2)–(3)](plaquette_low_mode_count.md).
Here $L$ is used for the Laplacian in this section only.
Take $v=Qv$. Drop the external edges from its nonnegative
Laplacian form. In the tree frame an internal edge transport
differs from identity in operator norm by at most $3/60$.
Commuting its step through the distinct directions of the
tree uses at most three admitted elementary plaquettes.
All seam signs cancel on these faces.

For the identity transports the internal form is half the
sum of squared edge differences, one unoriented copy per
internal edge. On a two-point direction its eigenvalues are
zero and one, with the constant and alternating eigenvectors.
Their tensor products give eigenvalues equal to the numbers
of alternating factors. The constant vector is absent in
every cell for $v=Qv$. A singleton direction adds zero.
Thus the square root of the identity-transport form is at
least $\|v\|$. In the norm of the difference of the edge
arrays, each endpoint occurs as the shifted end at most
four times. The triangle inequality gives
$$
   \langle v,Lv\rangle^{1/2}
       \ge (1-\sqrt{2}/20)\|v\|\ge (9/10)\|v\|,\qquad
   14\|Dv\|^2\ge (81/100-1/2)\|v\|^2 .
$$
This proves (1). In particular an exact zero mode is determined
by its transported cell means. The next step treats *every
height in an interval* with a common map, even for a spectrum
with arbitrarily close heights.

## 2. A polynomial fixed before the cuts

Use the depth $N$ of [Interval (1)](overlap_window_interval_dec28.md)
and $r=(1+N)^2$. For an integer $M\ge64$ put
$$
 \begin{aligned}
 p_M(c^2)&=\left(\frac{\sin(M\arcsin c)}{M c}\right)^2,
                 \qquad p_M(0)=1,\\
 g_M(c^2)&=\sum_{\substack{r\le j\le 2r-1\\\mathrm{binomial\ terms}}}
 \binom{2r-1}{j}p_M(c^2)^j(1-p_M(c^2))^{2r-1-j}.
 \end{aligned}                                                       \tag{2}
$$
The squared sine quotient is the squared modulus of the mean of
$M$ successive phases with angle increment $2\arcsin c$.
Pair opposite differences of indices and use $\cos(2\arcsin c)=1-2c^2$.
It is a polynomial of degree at most $M-1$ in $c^2$, between zero
and one. Moreover for $0<c\le1$,
$$
   p_M(c^2)\le (Mc)^{-2},\qquad
   1-p_M(c^2)\le 2 M^2 c^2 .
$$
For the second inequality bound each one minus cosine of a
difference of indices $j$ by $2\sin^2(j\arcsin c)\le 2 j^2 c^2$.
The binomial sum and its complement cost at most $(4p_M)^r$
and $(4(1-p_M))^r$, respectively. Therefore
$$
 \begin{aligned}
 0\le 1-g_M(c^2)&\le 4^{-r} &&(0\le c\le 1/(8M)),\\
 0\le g_M(c^2)&\le 4^{-r} &&(4/M\le c\le 1),\\
 (1-g_M(c^2))/c&\le 8M &&(0<c\le1).
 \end{aligned}                                                       \tag{3}
$$
In the last line use $1-g_M\le(8M^2c^2)^r$ below $1/(8M)$.
In particular $1-g_M$ vanishes at zero.

Write $g_M$ acting on vectors for $g_M(D^\dagger D)$.
For a unit vector $v=Qv$, (1) and the bound $|D|\le1$ give
$$
  \|\mathbf1_{[4/M,1]}(|D|)v\|^2\ge1/50-16/M^2 .
$$
Consequently
$$
      Q(1-g_M)Q\ge (1-4^{-r})(1/50-16/M^2)Q\ge Q/100.               \tag{4}
$$
Use the inverse of this compression **only on the range of $Q$**,
extended by zero on the cell means. Its norm is at most 100.
It has a fixed spectral lower bound even at a rank change of $D$.

## 3. One comparison row on an entire interval

For any given ordinary microscopic test row $w$ use
$$
 \boxed{\displaystyle
 T_M(w)=w g_M-w g_M Q\big(Q(1-g_M)Q\big)^{-1}Q(1-g_M).}             \tag{5}
$$
The right inverse in (4) yields $T_M(w)Q=0$. Its evaluation
uses only the transported cell means of the spinor, one per
sixteen sites in each full cell. With $n$ sites per axis
the rank of the row map is at most $12\lceil n/2\rceil^4$.
The input coefficients can use the whole original history.
The output is a genuine change of test even for a localized row.
For instance the distance of a unit row on one site of a full
cell to the space of possible rows is $\sqrt{15/16}$.

On the same draw, before choosing a height, one has
$$
 \begin{aligned}
 w-T_M(w)
   &=\left(w+w g_M Q\big(Q(1-g_M)Q\big)^{-1}Q\right)(1-g_M),\\
 \|T_M(w)\|&\le101\|w g_M\|,\qquad
 (w-T_M(w))E_0=0,\\
 \|(w-T_M(w)) K\|&\le808 M\|w\|,\\
 \|(w-T_M(w))\mathbf1_{[0,1/(8M)]}(|D|)\|
       &\le101\,4^{-r}\|w\|.                                      \tag{6}
 \end{aligned}
$$
For the third line use (3) and $c\|K E_c\|\le1$. The last line
is an operator estimate on the entire interval. Its validity
does not require that the eigenvectors restricted to any one
height be spread out.

The map intertwines gauge changes and the paired spin frames,
preserves each chirality and is linear in $w$ at fixed history.
Indeed $Q$ uses real adjoint transports with scalar seam signs,
and $D^\dagger D=(D+D^\dagger)/2$ is chiral and respects the
paired reality. All polynomials have real coefficients.
The inverse in (4) can equally be taken by the norm convergent
series in $Qg_M Q$ on the range of $Q$. The map is Borel.
Neither (5) nor (6) assigns a new spectral value to a cell.

## 4. Range of the extra measurement

The range here refers to the operation on an already given row.
It does not shorten a prescribed ray or change a blocking path.
Let $a=a_N$ be the fine spacing. We will use $M=64$ or a sequence
with $aM$ smaller than every fixed inverse power of $1+N$.
For such choices the map in (5) is approximable, to operator error
smaller than every power of $a$, by a gauge-covariant rule with
additional physical read radius tending to zero.

Here are details that avoid estimating the coefficients of (2)
in the monomial basis. Use the first $r$ terms in the inverse
series of §3. The error is at most $100(99/100)^r$.
For the Hermitian Wilson operator $H$ use the first $r$ terms
of the binomial series in $1-H^2/256$ in
[Locality §§1–2](marked_locality.md). On real admitted fields
the error in $D$ is at most $C(511/512)^r$. The truncation of
the polarity has spectrum in $[-1,1]$ since each partial
inverse square root is nonnegative and bounded by the exact
one at each eigenvalue of $H^2$. Thus the approximate half
overlap is still a contraction. Its squared modulus is a
positive contraction with the same error bound up to a
constant. To preserve chirality exactly one may average this
last matrix with its conjugate by chirality. This preserves
positivity, contractivity, locality and the error bound.

For a polynomial of degree $j$ bounded by one on $[0,1]$,
the operator difference on two Hermitian contractions with
spectra in this interval is bounded by $C(1+j)^3$ times
the norm of their difference. Indeed shift the interval
to $[-1,1]$ and take the cosine expansion. Each coefficient
has modulus at most two. For the Chebyshev polynomial
of degree $k$, subtract the two three-term recurrences.
The initial difference at degree one is the difference
of the arguments. Each subsequent forcing is twice this
difference times a contraction. The solution uses the
second-kind polynomials of degrees $i<k$, of norm at most
$i+1$ by the sine quotient. Summing gives $k^2$ times
the argument difference. Summing over $k\le j$ gives the
stated bound, also for noncommuting matrices.

Apply this with $j\le 2rM$ in (2). The powers in the truncated
inverse involve only contractions, so their telescoping costs
at most $C r^2$ further. At fixed plateau $\log M\le C(1+N)$
for the indicated choices. The total extra error is therefore
at most $C(99/100)^r+C r^2(1+2rM)^3(511/512)^r$, smaller
than every fixed power of $a$ by Interval (1).
Multiplying nearest-neighbor Wilson stencils adds their hop
radii. One can take the total physical radius at most
$C a M r^3$ including the tree edges. This tends to zero.
One can multiply on the right by $1-Q$ once more to keep
the exact cell support of the finite rule. We use (5) itself
when invoking its exact kernel identity.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
