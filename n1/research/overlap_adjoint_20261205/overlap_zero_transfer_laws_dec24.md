# A spectral test at zero mass and at fixed numbers of quartet insertions

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap C14.2, C18,
D01.2 and D02.2. Li Botao, operator. OpenAI Codex GPT-6 /root,
24 December 2026 UTC. Output [adjoint overlap](./).
Input main **644823ba4ecd2a2fabfc199a5f545e01fac52c39**.
Map 1.11.0, ledger **38bcf94e32d5e55b755904512dbe0111e81d1bcd**,
assessment **2770bc084ea02df6726fe578edc1b61631b9a404**.
Earlier repository inputs in this packet use this main.

[The all-depth estimate (1)](overlap_joint_cells_dec24.md),
blob **9956fe361c99586a66e08d1387e33503a547a1da**, uses
a positive action mass in the determinant at every division.
[At zero mass (5)–(8)](overlap_massless_bands_dec23.md)
the ordinary pairs between descending means were left intact.
Test these means at **every** resolution under the original
zero-mass probability, also under the undivided coefficients
that can charge its null sets. Require an estimate with the
thermal seam, both chiralities, the joint noise and the actual
unrestricted four-periods. Distinguish an estimate per unit
of a positive coefficient from one per unit of vacuum.
Seek distinct technical and scope reviews.

## 1. Measures

Keep [pressure §1](overlap_joint_pressure_dec24.md),
blob **6e79b5c437c79eb0dc0531cd15abe14cde9ca97e**, with
the same admissible $\xi$, gauge measure $d\mu_\beta$,
periodic spatial spin, antiperiodic time and periodic links.
For integers $i\ge j$ use
$$
 \begin{aligned}
 a&=(32\cdot3^j)^{-1},\quad N=32\cdot3^i,\quad V=N^4,\quad
 \beta=4/g^2=3\log(1/a)/\pi^2+\xi e^{-(32\cdot3^{2j})^8},\\
 \ell&=1+\log\beta,\qquad \epsilon=10^{-8},\qquad s=1/h_*,
 \quad h_*=\max\{2^l:l\in\mathbb N,\ 2^l\le\beta^{19/25}\}.
 \end{aligned}
$$
Use the [November polarity and half overlap, lines 14–64](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Lattice/Overlap.lean#L14-L64)
at **87963f7dd352d0ef4ef29b075298251b2d95ad86**.
For Hermitian Wilson $H$, chirality $\Gamma$ and
[charge $C$](measure_and_chiral.md) the exponent is
$+\lambda^T CD_m\lambda/2$. Thus
$$
 \begin{aligned}
 D&=(1+\Gamma\operatorname{sign} H)/2,\quad A=\Gamma D,\quad
 A^2=D^\dagger D=DD^\dagger=\operatorname{Re}D,\quad
 D_m=D+m(1-D),\\
 p(m1)&=\operatorname{Pf}(CD_m)
   =\prod_{\substack{1\le l\le3V\\\mathrm{quartets}}}
                     (v_l+m^2(1-v_l)),\qquad
 Z_m=\int p(m1)\,d\mu_\beta .
 \end{aligned}                                                       \tag{1}
$$
Here $v_l$ is the squared singular value on a quartet,
including zero and one. Use [the full coefficient laws §1](overlap_coefficient_laws_dec13.md),
blob **cfe0608166ac0852715f81b19fdab8077ea3b58b**.
Write $p_{2k},P_{2k}$ for the coefficients of $m^{2k}$ in
(1) and its integral respectively. In particular $P_0=Z_0$.
The pure gauge probability $\mathbb P_{\rm g}=d\mu_\beta/Z_{\rm g}$
uses $Z_{\rm g}=Z_1$. Denote by $\mathbb P_m$ the ordinary
law at mass $m$, and by $\mathbb P^{(k)}$ the probability
$p_{2k}\,d\mu_\beta/P_{2k}$. A field with $l$ zero quartets
has no weight for $k<l$. For $k\ge l$ the coefficient takes
all $l$ zero quartets and exactly $k-l$ of the others.

Fix $B>b_0>0$ and let $R$ be the least $32\cdot3^l$ at least
$e^{(8B+8)\beta}$. Take **all** $N$ above and integers
$$
 0\le k\le
 \begin{cases}
 V\beta^{-12}&N\le R^8,\\
 V/R^5&N> R^8.
 \end{cases}
 \qquad
  \log\|dP/d\mathbb P^{(k)}\|_\infty\le N^3\beta^{-2}.               \tag{2}
$$
Here $P$ is any probability satisfying the displayed bound.
This allows every $k\le N^3$ eventually. When translation
or gauge invariance is needed it is imposed on $P$ as well.
All estimates are for sufficiently large $j$, uniformly in
$i,k,P$. Constants can depend on $B,b_0$.

## 2. The count and the compression

Use the positive test $B_t=t^2/(A^2+t^2)$ for
$e^{-B\beta}\le t\le2e^{-b_0\beta}$, **independent** of the
action. Write
$$
 b_s(x)=s^2/(x^2+s^2),\quad
 f_s(x)=\tfrac14[\log(x^2+s^2)-b_s(x)-b_s(x)^2/2],\qquad
 F_s=\operatorname{Tr} f_s(|D|),\quad
 \Phi(y)=-\log(1-s^6/(y+s^2)^3).
$$
Set $\rho=\beta^{-3-2\epsilon}$. With $D_{\rm KL}$ the
divergence to the second law,
$$
 \boxed{\begin{aligned}
 P_{2k}&\ge Z_0,\qquad
 D_{\rm KL}(P\Vert\mathbb P_{\rm g})\le CV\ell^C\beta^{-9/5},\\
 P\{\operatorname{Tr} b_s(|D|)^3>V\rho\}&\le e^{-c V\rho},\\
 \mathbb E_P\operatorname{Tr} B_t&\le CV\beta^{-4-2\epsilon},\qquad
 \mathbb E_P\operatorname{Tr}\Phi(A^2+t^2)\le CV\rho .
 \end{aligned}}                                                     \tag{3}
$$
For translation invariant $P$ and a deterministic set of
sites $I$, also denoting its projection on all twelve slots
by $I$, the last two trace estimates hold with $V$ replaced
by $|I|$ for $I B_t I$ and $\Phi(I(A^2+t^2)I)$ on its range.

For the first lower bound use pressure (1) there at zero mass.
It gives $Z_0/Z_{\rm g}\ge e^{-CV\ell}$ since $F_s\ge-CV\ell$.
The [smooth density](gauge_weight.md) after removing
$e^{6\beta V}$ is bounded by a constant to the power $V$
times the exponential of minus $\beta$ times the sum of
face deficits $1-\operatorname{Tr}_{\mathbf 2}U_f/2$.
Its pure integral is at least $e^{-CV\ell}$ by keeping all
links within $\beta^{-1}$ of identity, using the fixed
positive collar there. Thus in $\mathbb P_0$, since $p_0\le1$,
the sum of deficits exceeds $V\ell^2/\beta$ with probability
at most $e^{CV\ell-V\ell^2}$. On the complement use
[sorted comparison (1)](running_overlap_spectral_density.md)
at the largest ternary side through $\beta^{1/3}$. The mean
squared discrepancy from the free singular list is bounded
by $C\ell^2\beta^{-1/3}$. The [free symbol](free_anchor.md)
lies strictly between zero and one on an open momentum set.
Counting its thermal grid gives at least $2cV$ free quartets
in $[2c,1-2c]$ in squared value for small fixed $c>0$.
Consequently at least $cV$ actual quartets lie in $[c,1-c]$
eventually. As in coefficient laws §3, on this event and
$p_0>0$ use the elementary symmetric sum of $(1-v_l)/v_l$.
For $k\ge1$ this yields $P_{2k}/Z_0\ge(c'V)^k/(2k!)\ge1$.
At $k=0$ there is equality. No upper bound on $i$ was used.

Put $v=e^{-b_0\beta}$ here. Pointwise
$p_{2k}\le v^{-2k}p(v1)$. Pressure (1) at zero and the scalar
log series imply
$$
 \begin{aligned}
 \log(Z_v/Z_0)&\le CV\ell^C\beta^{-3-3\epsilon},\\
 \log p(v1)&\le F_s-\tfrac1{12}\operatorname{Tr} b_s(|D|)^3
                                           +CVv^2/s^2 .
 \end{aligned}                                                       \tag{4}
$$
Indeed at a singular value $x$ replace
$\log(v^2+(1-v^2)x^2)$ by $\log y$ for $y=x^2+v^2$.
The difference $f_s(\sqrt y)-\tfrac14\log y$ is one fourth
the tail of the positive logarithm series beginning at
power three of $s^2/(y+s^2)$. The derivatives of $f_s(\sqrt y)$
and of this third power are bounded by $C/s^2$.
This proves the second line and integration proves the first.
By (2) and (4),
$$
 H_P=\log\|dP/d\mathbb P_v\|_\infty
 \le N^3\beta^{-2}+2b_0\beta k+\log(Z_v/Z_0)
 \le CV\ell^C\beta^{-3-3\epsilon}.
$$
Jensen gives $D_{\rm KL}(P\Vert\mathbb P_{\rm g})\le
2H_P+\log\mathbb E_{\rm g}(Z_{\rm g}p(v1)/Z_v)^2$.
Apply pressure (1) at $v$. On the trace event in (3)
the negative term in (4) absorbs $H_P$ and the log integral
of $e^{F_s}/Z_v$ against $d\mu_\beta$.

Finally $\mathbb E_P(F_s-\log p(v1))\le H_P+
\log(\int e^{F_s}d\mu_\beta/Z_v)$ by Jensen. Apply
[pressure §2](overlap_joint_pressure_dec24.md) with
$z=2e^{-b_0\beta}$ and comparison mass $v$ in the scalar
inequality there. Each slot $x\le e^{-b_0\beta/2}$ costs
at least $b_0\beta/2$ in $\Phi(x^2+z^2)$ and at most
$C_B\beta$ in $\Phi(x^2+t^2)$. Above it use
$b_t(x)\le4e^{-b_0\beta}$ and $\Phi(y/2)\le C\Phi(y)$.
This proves both averages. Convexity of $\Phi$ by the
positive series and scalar Jensen in each compression
eigenvector give the compressed estimate by translation
of the site trace. This uses the spin signs at the seam.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
