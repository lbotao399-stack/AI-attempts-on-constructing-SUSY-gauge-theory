# A sharper thermal pressure bound from groups of 666 steps

Part of the adjoint overlap D11 supplier for [#1655](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1655).
This calculation is on input
`2132234d97c878a75827fbc268fe8642d228f42d`. In this note
`A` denotes `n1/research/overlap_adjoint_20261205` at that commit.
A short source name such as **depth** means
`A/overlap_folded_depth_dec24.md`, with the name substituted literally.
We use the analytic lemmas there. The new estimate groups consecutive
steps in a fixed finite expansion, retaining the physical scalar and
the original number of steps.

## Statement on the auxiliary spin character

Use **bands** (1), **vacuum** lines 12–26 and
`A/overlap_current_flow_sea_dec24.md` lines 7–57. Here $d\mu_0$ is
the untwisted gauge product with the original smooth collar and periodic
$SU(2)$ links. The thermal character has periodic space and AP time.
Let $N=32\cdot3^i$, $V=N^4$, $\beta/\log N$ in a fixed compact
positive interval and $\ell=1+\log\beta$. Use the adjoint
$D=(1+\Gamma\operatorname{sign}H)/2$ at Wilson height one,
$D_m=m+(1-m)D$ and $Z_m=\int p_m\,d\mu_0$ with
$p_m=\operatorname{Pf}(CD_m)=|\det D_m|^{1/2}$ in the original
positive-exponent orientation. Put
$$
\begin{aligned}
 h_* &= 2^{\lfloor(19/25)\log_2\beta\rfloor},\qquad s_*=1/h_*,\\
 b_s(x)&=\frac{s^2}{x^2+s^2},\qquad
 f_s(x)=\tfrac14\big(\log(x^2+s^2)-b_s(x)-b_s(x)^2/2\big),\\
 F_s^{(m)}&=\operatorname{Tr} f_s(|D_m|),\qquad
 \mathcal M_m=\int e^{F_{s_*}^{(m)}}d\mu_0 .
\end{aligned}
$$
The trace counts all $12V$ complex slots of one Majorana.
Take $R$ the largest ternary power through $\delta\beta/\ell^2$.
Let $G_0,G$ be the events of **transport** lines 62–85 and
`A/overlap_path_frames_dec20.md` lines 36–63 at chord constants $K,2K$,
respectively. At constant $K'$ impose on each closed $R$-cube the
rectangle bound $K'\sqrt{L_I\ell/\beta}$ for longer side $L_I$
and the coarse edge bound $(3K'+2)\sqrt{R\ell/\beta}$ in the original
frame. Choose $K$ sufficiently large, then $\delta>0$ sufficiently
small for the form and floor lemmas at $2K$. The resulting framed
segment estimate is (2) of that frames file.

Uniformly for $0\le m\le1$ including $m=0$, for large $N$ we obtain
$$
\boxed{\quad
 0\le\log\frac{\mathcal M_m}{\int_G e^{F_{s_*}^{(m)}}d\mu_0}
 \le V\epsilon_\beta,\qquad
 0\le\log\frac{\mathcal M_m}{Z_m}\le V\epsilon_\beta,\qquad
 \epsilon_\beta=C\ell^C\beta^{-3-3/200000}.\quad}                 \tag{D}
$$
Constants can be enlarged independently of $m$. In particular
$V\epsilon_\beta=o(M)$ for $M=V\beta^{-3-1/100000}$.
The old power in **vacuum** (4) was $3+3/10^8$.
The following proof keeps the smooth remainder estimates needed for
the cutoff derivatives while improving that power.

## Grouping the expansion

In **depth** (1) use
$\alpha=2/3+1/200000$, the largest dyadic $T\le\beta^\alpha$
and $n=12000$. Thus $T>\beta^\alpha/2$, $T\le h_*\le\beta^{4/5}$.
All the restricted lengths are still in **locality** §1 and
**scales** §§1–3. The depth and hence the number of successive
analytic domain shrinkages stay fixed. Constants and fixed powers of
$\ell$ below may depend on this depth. There are at most $C\ell^C$
histories since each step has polynomially many choices in $\ell$.

For an incoming centered family at length $d$ use the joint scalar
and derivative majorant $A$ of **scales** (1), with smooth scalar
majorant $A_{\rm s}$ of (2) there. Here $A$ in formulas is a number.
A first-type step at length $k=\max(d,r)$ and a second-type step
at a longer force length $h$ have respective $A$ multipliers bounded,
up to $C\ell^C$, by $\beta^{-1}k^{3/2}$ and $\beta^{-1}h/k$.
These are **scales** (4),(7) with the factor in **depth** (1).
Write $u=3\alpha/2-1>0$, $v=\alpha-1<0$ for the individual upper
exponents in $\beta$.

For a string of $j$ first-type steps ending at length $D_*$ we
also have the following multiplier on the incoming $A$,
$$
 C\ell^C\beta^{-j}D_*^{8+3j/2-\lfloor j/3\rfloor/25}.             \tag{B}
$$
To verify the scope of **depth** (4)–(5), lines 126–162, work on the
last length domain throughout the string. The initial scalar bound
is at most $C A d^{-4}w_{D_*}(a)$ at smoothing $a$, by restriction
to $\min(a,d)$. All intervening forces have lengths at most $D_*$.
Each consecutive triple costs $C\ell^C D_*^{9/2-1/25}$ by
**pair** (6), and each leftover step costs $C\ell^C D_*^{3/2}$
by **iteration** (2). Intermediate constants are killed by the next
operator. The final centering costs at most a constant factor. Recover
the derivative majorant once, by Cauchy at smoothing one on a larger
domain, paying $C\ell^C\sqrt{D_*}$ per tested bond, $2\sqrt{D_*}$
for the weight, $C\ell^{16}D_*^4$ for nearby anchors and $D_*^3$
for the normalization. **Locality** (2) makes the exterior negligible
to arbitrary fixed inverse power. Dropping $d^{-4}\le1$ gives (B).
This argument needs the incoming $A$ alone. The proof of (B)
is independent of the improved $A_{\rm s}$ estimate below.
Additive locality errors can be made negligible even after the finite
sequence of polynomial multipliers.

Divide **each prefix** of a history into successive groups of 666
and a final part of length at most 665. For a complete group with
at least one second-type step the one-step estimates give exponent
at most $665u+v=-394009/1200000<-8/25$. For an all-first group apply
(B) with $j=666$. The power of $D_*$ in (B) is positive, so its
replacement by $T$ gives exponent at most
$$
 666u+\alpha(8-222/25)=-8725141/15000000<-29/50 .
$$
We may restart (B) on the next group since it recovered both parts
of the incoming majorant. The final part costs at most $665u<1/200$.
Thus at every generation $A\le C\ell^C\beta^{1/200}$. At generation
12000 there are 18 complete groups and 12 steps left, giving exponent
at most $-18(8/25)+12u<-7/2$. Applying the worst one-step exponent
12000 times without grouping would give $12000u=9/100$ and would
lose the smooth estimate.

For each second-type output the exponent is at most $1/200+v<-1/50$.
For a first-type output use **depth** §2, lines 65–124, on the last
one or two steps. For $r\ge k^{1/50}$ use its (3) at $a=k$. For
shorter $r$ a seed or a second-type input has the unweighted bound.
For a first-type input with preceding interval parameter through
$k^{49/50}$ the two-step cost is at most $C\ell^C k^{3-1/25}$
before $\beta^{-2}$. Above that range **pair** (1) costs
$C\ell^C k^{29/10}$, also when the length increases by the time
split of **depth** lines 99–112. These estimates include evaluation
at flat links. With the new bound on every earlier prefix,
$A_{\rm s}+\beta^{-1}k^4|J_x(1)|$ therefore has exponent at most
$$
 \tfrac1{200}+\max\{-1+\alpha(3/2-1/25),-2+\alpha(3-1/25)\}
 =-162389/7500000<-1/50 .
$$
This recovers all three estimates in **depth** (2) with the changed
first exponent. The terminal heat scalar at length $T$ in **depth**
(6) still costs $C\ell^C q_0^2/T^3$ per site by **scales** (3),
centering and the vanishing first derivative. Here
$q_0=\ell^{32}/\sqrt\beta$ and $q_0\sqrt T\,\ell^P\to0$ for each
fixed $P$. Its price is $O(\ell^C\beta^{-1-3\alpha})$ with
$1+3\alpha=3+3/200000$.

## From the new exponents to the original integrals

Use the massive seeds of `A/overlap_current_flow_sea_dec24.md`
lines 33–133. The operator under a dyadic band integral is the cube
of $y^2/(m^2+(1-m^2)(\Gamma D)^2+y^2)$, with the minus sign and
$dy/(2y)$ of that source. For $m<1$ its effective height is
$\sqrt{m^2+y^2}/\sqrt{1-m^2}$. At height through $1/2$ the dyadic
length $d$ of the effective height is at most the band length $h$
and the prefactor costs $C(d/h)^6$. Larger heights use the fixed
contour estimate of item 2 there, which includes $m=1$ separately.
Items 3–4 give locality and the massive force hypotheses, including
the Hessian symmetries. Thus both initial sizes are $C\ell^C$ and
the very same argument applies at each fixed mass, also at zero.
The centered families vanish for $m=1$.

Retain **patches** (1)–(6), with $D_k$ the least ternary power at
least $k\ell^6$. The largest $9D_{h_*}$ is $o(R)$ and
$q_0\ell\sqrt{9D_{h_*}}=o(1)$. Keep the same masks and rejected-box
count $J(c)$. The omitted bands in **patches** (4) cost
$C\ell^C Vq_0^2/T^3$ in addition to the indicated rejection term.
The velocity bound in (6) becomes $C\ell^C\beta^{1/200}q_0\le\ell^{-3}$.
All intermediate maps with velocity scaled by $\beta^{-1}$ preserve
the open support in both directions by the stationary collar. Their
displacement is at most $C\ell^C\beta^{-3/2+1/200}$. Thus the
telescopes in **transport** lines 70–85 still give
$J(1;U(p))\le J(1/2;U)$ and $\Psi_m(G_0)\subset G$ at time one.

In **divergence** (1) the failed-box exponents from §1, lines 97,
135–136, 190 and 209 are now bounded by
$$
 \max\{v,-1+1/200,-2+1/200+3\alpha/2,-1+1/200+\alpha\}<-1/50 .
$$
The constant removal costs $\beta^{-1/50}$ times a polylogarithm
by the smooth bound above. The collar remainder at line 115 costs
$C\ell^C V\beta^{-7+1/200}$ and the surviving last generation in
§4 costs $C\ell^C V\beta^{-7/2}$. Both are absorbed in $V\epsilon_\beta$.
Consequently the bound on the full density derivative after its
field-independent subtraction is
$V\epsilon_\beta+C\ell^C\beta^{-1/50}J(1)$.

Integrate by **transport** (3) and **vacuum** (2)–(4). More explicitly
let $W=F_{s_*}^{(m)}-F_{s_*,{\rm f}}^{(m)}$ subtract the identity-link
value. The Haar area formula and **patches** (4) give, for the same
field-independent $c_{\beta,m}$ and any measurable event $E$,
$$
\begin{aligned}
 \mathbb E_{\rm g}\mathbf1_E e^W
 &\le e^{c_{\beta,m}+V\epsilon_\beta}
                   \mathbb P_{\rm g}(\Psi_m^{-1}E)^{1/2},\\
 \mathbb E_{\rm g}\mathbf1_G e^W
 &\ge e^{c_{\beta,m}-V\epsilon_\beta}\mathbb P_{\rm g}(G_0).
\end{aligned}
$$
Here $\mathbb P_{\rm g}$ normalizes $d\mu_0$. In the upper estimate
Cauchy–Schwarz doubles the coefficient
$C\ell^{24}+C\ell^C\beta^{-1/50}=o(\ell^{63})$, so **patches** (2)
absorbs its exponential moment at an arbitrarily small inverse power
per site. On $G_0$ the counts vanish. Its pure log cost is at most
$CV\ell^9\beta^{-4}$. Division for $E$ the whole space cancels the
two common scalars and gives the first part of (D).

Finally take $u_0=1/(8R)<s_*$. Let $C_m(u_0)$ floor each singular
value of $D_m$ at $u_0$ in the half product. The mass identity
$|D_m|^2=m^2+(1-m^2)|D|^2$ and
`A/overlap_path_form_dec20.md` (5) give at most $CV(x+R^{-1})^4$
slots through $x$ on $G$. Below $s_*$ the upper difference per slot
between $f_{s_*}$ and the floored half logarithm is at most
$\frac14\log(2s_*^2/u_0^2)$. Above $s_*$ the bound is
$(s_*/x)^6/12$ by `A/overlap_thermal_flow_comparison_dec24.md` (2).
Dyadic summation followed by `A/overlap_path_floor_dec20.md` (1)
gives
$$
 \int_G e^{F_{s_*}^{(m)}}d\mu_0
 \le e^{CV\ell s_*^4}\int_G C_m(u_0)d\mu_0
 \le e^{CV\ell(s_*^4+R^{-4})}Z_m .
$$
Since $s_*^4\le16\beta^{-76/25}$, this proves the upper bound in
(D). The lower bound follows from $f_s(x)\ge\frac12\log x$ with
the extended value at zero. In fact $f_s(x)\ge\frac12\log s-3/8$
also. As in `A/overlap_current_flow_sea_dec24.md` lines 135–191 this
yields, upon deleting the smallest $k$ complex slots in the half
product,
$$
 \int_E p_m^{[k]}d\mu_0\le
  \exp(Ck\ell+V\epsilon_\beta)Z_m
            \mathbb P_{\rm g}(\Psi_m^{-1}E)^{1/2}.
$$
This deletion convention uses two complex slots per skew pair.
There is no division by a fieldwise vacuum. This auxiliary thermal
argument supplies no change of spin seam or flux, no normalized
source limit, and no bounded fixed-rank ratio.

## Check

Run `python3 -I -B -W error check_depth.py` in this directory.
It tests the rational inequalities, including the bounds for all
12001 prefix lengths. It does not evaluate the interacting integrals
or verify the imported analytic lemmas.

OpenAI Codex, `/root/locate`, under Renko6626.
