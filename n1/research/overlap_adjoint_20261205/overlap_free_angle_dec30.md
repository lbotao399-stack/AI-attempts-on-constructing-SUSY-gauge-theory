# The occupied inverse at every real momentum

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Li Botao, operator. OpenAI Codex GPT-6 /root, 30 December 2026 UTC.
Adjoint overlap C16–C17, Xu U03–U04.
[Input c449a795](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/c449a7957e4eb68068ccabfe700c876afbed59f9).
[Lean proof](FreeAngle/README.md).

We prove [signed cell (7)](overlap_signed_cell_dec30.md#5-compression)
for the smooth column with entering width $M=2k+1$, block side $L=2l+1$
and outgoing width $LM=2(l+Lk)+1$, for all nonnegative $k,l$.
Use [November Lemma 119.2, (119.17)](https://github.com/yang-mills-group/OpenAI-informal-20261115/blob/6ca21d98b4022263fd7f2a3de5b5913b8495ee02/continuum-yang-mills-theory.pdf#page=968)
and [the augmented inverse](overlap_occupied_ends_dec24.md#1-the-augmented-inverse).
The calculation solves both equations even at the principal zero.

## 1. Exact coordinates

Take coarse momentum $p\in[-\pi,\pi]^4$. For each centered alias
$j\in\{-l,\ldots,l\}^4$, put $q_j=(p+2\pi j)/L$. On the offsets
$i\in\{0,\ldots,L-1\}^4$ use the columns $L^{-2}\exp(\mathrm i q_j\cdot i)$.
Their scalar products are
$$
 L^{-4}\sum_{\substack{i\in\{0,\ldots,L-1\}^4\\\mathrm{offsets}}}
 e^{\mathrm i(q_j-q_h)\cdot i}
 =\mathbf 1_{\{j=h\}} .
$$
Indeed translation of the offsets by any integer vector permutes them.
Its carry contributes identical factors to the two columns. A nonzero
scalar product therefore gives equality of the characters on each
unit vector, hence $j=h$. Leave the coarse spin unchanged.

With the [smooth choice of (1)–(2)](overlap_occupied_bands_dec24.md#1-two-uses-of-the-same-calculation),
$h_L$ is the product of the four normalized centered averages,
$v_M$ the smooth graph vector. Write $X_j=-\mathrm i\gamma\cdot v_M(q_j)$
for the spin map restricted from plus to minus and $X'=-\mathrm i\gamma\cdot v_{LM}(p)$
on the coarse spin. Use these graph equations only off the origin.
The [folded kernel](FreeAngle/FreeAngleFold.lean) acts diagonally.
Indeed the displacements $Lr+h-i$ with cell displacement $r$ and
offset $h$ enumerate the cover once, and
$$
 e^{\mathrm i p\cdot r}e^{\mathrm i q_j\cdot h}
 =e^{\mathrm i q_j\cdot i}e^{\mathrm i q_j\cdot(Lr+h-i)} .
$$
Absolute summability recovers the fine sign at $q_j$. The same
calculation on the single coarse slot gives its sign at $p$.
In the row each of the four offset sums gives one centered average.
The carry supplies the translation of the four uncentered boxes by
$-2(L-1)$ in each direction. The coefficient is real,
$$
 t_j=L^{-1/2}h_L(q_j)^4 .
$$
For a centered $M$-alias $r$ the combined label is $j+Lr$,
uniquely by Euclidean division. The sine telescoping identity
$h_{LM}(q)=h_L(Mq)h_M(q)$ holds also at a vanishing component
by the finite average. Thus the weight of this combined alias is
$$
 \frac{h_{LM}((q_j+2\pi r)/M)^8}{LM}
 =t_j^2\,\frac{h_M((q_j+2\pi r)/M)^8}{M},\qquad
 X'=\sum_{\substack{j\\\mathrm{aliases}}}t_j^2 X_j .              \tag{1}
$$
See [grouping](FreeAngle/FreeAngleAlias.lean) and
[spin action](FreeAngle/FreeAngleSpin.lean).

## 2. Direct inverse

In the native spin frame, $+$ selects components $0,3$ and $-$
selects $1,2$. Let $P$ be the fine occupied projection and $H$ the
coarse occupied projection. The input is $Pu=u$, $Hw=0$.
The target entries $f_j$ have plus chirality and $g$ has minus chirality.
The exact equations in [these coordinates](FreeAngle/FreeAngleOutput.lean) are
$$
 f_j=u_{+,j}+t_j w_+,\qquad
 g=\sum_{\substack{j\\\mathrm{aliases}}} t_j u_{-,j}+w_- .         \tag{2}
$$
The principal coefficient obeys $t_0\ge 2^{-16}/\sqrt L$,
since $|\sin(x/2)|\ge |x|/\pi$ and
$L|\sin(x/(2L))|\le |x|/2$ on $[-\pi,\pi]$, with value one
for the average at zero. Set $y=f_0/t_0$ and compute the coarse spin
$$
 \mathrm{reading}
 =y+g-\sum_{\substack{j\ne 0\\\mathrm{aliases}}}
                    t_jX_j(f_j-t_jy).
$$
Suppose the nonprincipal entries obey $u_{-,j}=X_j u_{+,j}$.
For $p\ne0$, substitution of (1)–(2) gives
$$
 \mathrm{reading}-w
 =\frac{u_{+,0}}{t_0}+X'\frac{u_{+,0}}{t_0}
                  +t_0(u_{-,0}-X_0u_{+,0}) .
$$
The last term is minus. Hence $\mathrm{reading}-w$ is occupied
exactly when the principal fine entry is occupied.
For $p=0$ the zero-momentum overlap operator vanishes, so both
zero-momentum occupied spaces are minus spin. Directly,
$(\mathrm{reading}-w)_+=u_{+,0}/t_0$. This proves the same equivalence
without division by a momentum. In both cases the unique solution is
$$
 \begin{aligned}
 w&=(1-H)\mathrm{reading},& u_{+,j}&=f_j-t_j w_+,\\
 u_{-,j}&=X_j u_{+,j}\quad(j\ne0),&
 u_{-,0}&=\frac{g-w_--\displaystyle\sum_{\substack{j\ne0\\\mathrm{aliases}}}
 t_j u_{-,j}}{t_0}.
 \end{aligned}                                                       \tag{3}
$$
These assignments satisfy both equations. The equivalence just proved
gives $Pu=u$. Conversely (2) forces all entries in (3).
See [complete_read and solve_modes](FreeAngle/FreeAngleSolution.lean).

## 3. Uniform bound

Use the Euclidean direct sum norm and put $N=\|(f,g)\|$.
The constants in [the bound](FreeAngle/FreeAngleBound.lean) use
the convergent series
$$
 \mathrm{axisSum}=\sum_{\substack{r\in\mathbb Z\\\mathrm{axis\ weights}}}
                          (1+|r|)^{-2} .
$$
In the following formulas use the Lean names for the constants.
By the absolute alias estimate and the component bound on $v_M$,
$$
 \begin{aligned}
 \|t\|_2^2&\le 256\,\mathrm{axisSum}^4/L,\qquad
 \mathrm{aliasPrice}=16\,\mathrm{axisSum}^2,\qquad
 \mathrm{principalPrice}=2^{16},\\
 \|q_j\|_\infty&\ge\pi/L\quad(j\ne0),\\
 \|X_j\|&\le L\,\mathrm{slopePrice}\quad(j\ne0),\qquad
 \mathrm{slopePrice}=4(\pi^2/2+128\pi^2\mathrm{axisSum}^4)/\pi .
 \end{aligned}
$$
For any nonnegative $D$, if $\|w\|\le D\sqrt L N$, then
$$
 \|f-tw_+\|\le (1+\mathrm{aliasPrice}\,D)N
               =\mathrm{columnPrice}(D)N .
$$
Applying the nonprincipal maps gives a bound
$L\,\mathrm{offPrice}(D)N$ with
$\mathrm{offPrice}(D)=\mathrm{slopePrice}\,\mathrm{columnPrice}(D)$.
Apply this first with $y$ in place of $w$ and
$D=\mathrm{principalPrice}$. Cauchy–Schwarz gives
$$
 \|w\|\le\|\mathrm{reading}\|
 \le\left(\mathrm{principalPrice}+1+
  \mathrm{aliasPrice}\,\mathrm{offPrice}(\mathrm{principalPrice})\right)
     \sqrt L N=\mathrm{vacantPrice}\sqrt L N .
$$
Now take $D=\mathrm{vacantPrice}$ in the preceding bounds. By (3),
$$
 \begin{aligned}
 \|u_{-,0}\|&\le\mathrm{principalPrice}
 (1+D+\mathrm{aliasPrice}\,\mathrm{offPrice}(D))LN,\\
 \|(u,w)\|&\le \|u_+\|+\|u_-\|+\|w\|\le BLN,\\
 B&=\mathrm{columnPrice}(D)+\mathrm{offPrice}(D)+D+
 \mathrm{principalPrice}(1+D+\mathrm{aliasPrice}\,\mathrm{offPrice}(D)).
 \end{aligned}                                                       \tag{4}
$$

## 4. Application to the signed pair

Let $U$ retain fine plus and coarse minus spin,
$\mathcal P_0=P\oplus(1-H)$, and $W_0$ be the free row (2) after
$\mathcal P_0$. Solve (3) on the columns of $U$ to obtain $Q$.
The solutions are in the projected space. Uniqueness applied to
$W_0\mathcal P_0=W_0$ gives
$$
 W_0Q=U,\qquad QW_0=\mathcal P_0,\qquad
 \mathcal P_0Q=Q,\qquad \|Q\|\le BL\|U\|\le BL .
$$
The joint unitary on offsets and coarse spin conjugates all three
operators. Thus the same equations hold in cell coordinates.
Every torus point has a representative in the cube used in §1.
This proves [smooth_frame](FreeAngle/FreeAngleFrame.lean).

For the signed fine and coarse links, use
[the loop and straight link conditions](overlap_signed_cell_dec30.md#3-physical-projections)
with cap $\delta\ge0$, wave multiplier $|z-1|\le\delta$ and
incoming graph of weighted norm at most $\delta$. At the rate $a=b/L^3$
of [signed cell §2](overlap_signed_cell_dec30.md#2-products-and-analytic-bounds),
there exist $b,\varepsilon>0$ independent of $M,L$, period and
deck character such that $\delta L^{56}\le\varepsilon$ gives
[signed cell (8)–(10)](overlap_signed_cell_dec30.md#5-compression)
with $B$ from (4). Indeed apply
[smooth_threshold](FreeAngle/FreeAngleFrame.lean) and
[PairData.resolvents](SignedCell/SignedCellGrams.lean).
The latter applies on $(B^2+1)L^2|\omega|\le1/2$ for the spectral
parameter $\omega$. The stated weight controls endpoints. The
measured one-box projection, integrated history and continuum
mass gap are separate obligations.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
