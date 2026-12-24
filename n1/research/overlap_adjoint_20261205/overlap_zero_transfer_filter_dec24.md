# Extracting a fixed mass coefficient before the square root

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C14.2 and C18. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [the laws (1)–(4)](overlap_zero_transfer_laws_dec24.md)
at **cbfa16139c7013a75405e1ff731c01f03fdd44bf**.
Here $N\le R^8$, so $\log V\le C_B\beta$. The numbers $k$
and $\rho$ are the quartet count and $\beta^{-3-2\epsilon}$.
Use no lower bound on a singular value of $D$.

## 1. Local columns and two degree weights

Let $X,Y$ be two arrays of links with axial distance between
their endpoint sets at least $d$, with
$\beta\ell^2/4\le d\le N/2$. Fix the other links $W$.
Each face misses one array. Work on the support of the
product of the two pure conditional probabilities.
Keep $\omega=s$, and in [the local filter (3)–(7)](overlap_spatial_filter_dec22.md),
blob **fab514213ca0ba8c9ecff284d84b747e0d55108b**, take
$M=A=\Gamma D$, $l=\lfloor d/200\rfloor$ as its truncation
length and
$$
 f(x)=b_s(x)^3,\qquad q(x)=(x+\mathrm i s f(x))^{-1},\qquad
 j(x)=-\tfrac12\log(x^2+s^2f(x)^2).
$$
Use the same local columns $Q_c,J_c,F_c$ for $q,j,f$.
For each column compress the length-$l$ sign truncation to
the ball of radius $l$ before taking the function.
The proof of filter (5)–(6) requires just the Wilson gap,
polynomial ball counts and $sd/\ell\to\infty$. Hence
$$
 \begin{aligned}
 \|Q_c-q(A)\|+\|J_c-j(A)\|+\|F_c-f(A)\|&\le C e^{-csd},\\
 \|Q_c^{-1}\|&\le3,\qquad
 |\log|\det Q_c|-\operatorname{Tr}J_c|\le CV e^{-csd}.
 \end{aligned}                                                       \tag{1}
$$
Split the trace of $F_c$ into sites within axial distance
$4l$ of $X$, those within $4l$ of $Y$, and the rest.
Let $\mathcal G$ require each part to be at most $2V\rho$.
The diagonals are nonnegative. Both this restriction and
$\exp(-\operatorname{Tr}J_c/2)$ factor at fixed $W$ since
the columns use links within $3l+1$ of their center.
By (1) and laws (3),
$$
 \mathbb P^{(k)}(\mathcal G^c)\le e^{-cV\rho},\qquad
 \operatorname{Tr}f(A)\le7V\rho\quad\text{on }\mathcal G .
$$
For $u=b_s(x)$ the scalar identity
$$
 -j(x)/2-f_s(x)=\tfrac14[\log(1-u+u^7)+u+u^2/2]\le C u^3
$$
follows by expansion at zero and continuity on $[0,1]$.
Thus on $\mathcal G$
$$
 |\det Q_c|^{-1/2}+\exp(-\operatorname{Tr}J_c/2)
                               \le 2\exp(F_s+C V\rho).              \tag{2}
$$
In particular the price of the divisor is paid at the
third-order trace scale, without replacing $s$ by a mass.

Take $T=\beta^6$ and a complex scalar $\zeta$ of modulus
$e^{-2T}$. In [the determinant expansion (1)–(2)](overlap_spatial_expansion_dec22.md),
blob **c8f87d9d6ac55c140a69ce9b9986348e2a412ed9**,
use $M(\zeta)=\Gamma D_\zeta$, truncation length $l$,
$J=\lceil V^2\rceil$ auxiliary copies and the **fixed**
$Q_c$ of (1). Explicitly substitute $\zeta$ for $m$ in
the physical truncation and each return block, leaving
the auxiliary shifts unchanged. All entries are polynomials
in $\zeta$. Use bins of width $r=\lceil C_1\ell/s\rceil$
in the axial distance to $X$ capped at $d$. For bin
difference $\Delta$ in absolute value, multiply the physical
difference from identity by $z^{1+\Delta}$ through
$\Delta\le\lceil\beta^8\rceil$ and by $w^{1+\Delta}$
thereafter. Each auxiliary difference entry gets $w^l$.
Write $F(\zeta,z,w)$ for the determinant. At $z=w=1$
it equals $\det(M_J(\zeta)Q_c)$ with
$\|M_J(\zeta)-M(\zeta)\|\le Ce^{-clJ}$.

For sufficiently small fixed $\gamma>0$ one has
$$
 \begin{aligned}
 \sup_{|z|,|w|\le e^\gamma}|F(\zeta,z,w)|
      &\le e^{CV\rho}\quad\text{on }\mathcal G,\\
 \sup_{|w|\le e^\gamma}|F(\zeta,1,w)|^{1/2}
      &\le 2|\det Q_c|^{1/2}p(e^{-T}1)
                          \quad (d\ge\beta^{12}).
 \end{aligned}                                                       \tag{3}
$$
Indeed the physical difference at zero has trace norm at
most $C V\rho$ by $|1-xq(x)|\le C f(x)$, (1) and the
sign truncation. The scalar perturbation costs
$CV e^{-2T}/s$ in trace norm. Both difference kernels have
the entry decay $C s^{-C} e^{-cs\,\mathrm{dist}}$ by
filter (6) and convolution. As in expansion §2 use the
three signed Fourier masks of bin differences $0,\pm1$,
each contractive in trace norm. All other weighted entries
cost $C s^{-C}e^{-csr}\le\rho$ in absolute row and column
sums for $C_1$ large. Eliminating the auxiliary shifts
costs $Ce^{-cl}$ in norm by their geometric bound, uniform
in $J$ and $\zeta$. Use $|\det(1+E)|\le e^{\|E\|_1}$.

For the second line, set $z=1$ first. After elimination
and right multiplication by $Q_c^{-1}$ the difference
from $A$ has norm bounded by
$$
 C(e^{-2T}+e^{-cl}+s^{-C}e^{-csr\beta^8})\le C'e^{-2T}.
$$
Every ordered singular value is at most the original
one plus $C'e^{-2T}$, hence at most $1+C'e^{-T}$ times
the corresponding singular value of $D_{e^{-T}}$ by (1)
of the laws. Use $Ve^{-T}\to0$ here. This proves (3).

## 2. A positive comparison for the coefficient

Use the caps
$$
 K=\lceil C_2 V\rho\ell\rceil,\qquad
 K'=\begin{cases} K& d<\beta^{12},\\
       \lceil C_2 V\ell/\beta^6\rceil& d\ge\beta^{12}.
       \end{cases}
$$
Let $F_*$ be $[\zeta^{4k}]$ of the $z,w$ polynomial through
the two respective caps evaluated at $(1,1)$. Set
$$
 p_*=\mathbf1_{\mathcal G}|F_*|^{1/2}|\det Q_c|^{-1/2},
 \qquad
 p_\square=\left([\zeta^{4k}]\,p(\zeta1)^2\right)^{1/2}.
$$
The coefficient inside this last square root is real
nonnegative. The two bounds needed for the original law are
$$
 \boxed{\begin{aligned}
 p_{2k}&\le p_\square\le\sqrt{2k+1}\,p_{2k},\\
 \int|p_*-p_\square|\,d\mu_\beta
                      &\le e^{-c V\ell/\beta^6}P_{2k}.
 \end{aligned}}                                                     \tag{4}
$$
The convolution has its middle term $p_{2k}^2$.
By [log concavity (4)](overlap_exterior_marks_dec13.md),
blob **224600591d631afdbf8ff4699f3f48db438a3905**,
the coefficient sequence has interval support and
$p_{2j}p_{4k-2j}\le p_{2k}^2$. Use zero outside its support.
This includes every possible multiplicity of zeros and ones.
Moreover $\det M(\zeta)=\det(\Gamma C^{-1})p(\zeta1)^2$
with constant of modulus one. Thus extracting the coefficient
of the full determinant **before** taking its absolute square
root gives precisely $p_\square$ after paying the divisor.

For the second line on $\mathcal G$ take first the $w$ tail
at $z=1$, then the $z$ tail among retained $w$ coefficients.
Cauchy on the $\zeta$ circle costs $e^{4kT}$ after the
square root. The two-variable Cauchy tails of (3), first
line, cost at most $C\exp(CV\rho-\gamma K/2)$ after the
square root whenever the relevant cap is $K$. This uses
$\big||u|^{1/2}-|v|^{1/2}\big|\le|u-v|^{1/2}$.
By (2), pressure (1) at zero and $4kT\le4V/\beta^6$,
these integrated errors are at most $e^{-cK}Z_0$ for
$C_2$ large. At $d\ge\beta^{12}$ use (3), second line,
for the first tail. Its divisor cancels, leaving at most
$$
 C e^{4kT-\gamma K'/2} Z_{e^{-T}}\le e^{-cK'} Z_0
$$
by [massless boxes (2)](overlap_massless_boxes_dec23.md),
blob **d59b0d2e1ca7ac0da377eebe1455922f92e6d2cc**,
since $N^3+V(1+\log T)/T\le C V\ell/\beta^6$.

At the finite end the divisor cancels as well. Multilinearity
bounds the determinant difference before the square root
by $12V C e^{-clJ} 3^{12V-1}$ on the $\zeta$ circle.
The extraction cost and $Z_{\rm g}/Z_0\le e^{CV\ell}$ are
absorbed by $J\ge V^2$. On $\mathcal G^c$ the first line of
(4) and its $\mathbb P^{(k)}$ probability give the estimate.
Use $P_{2k}\ge Z_0$ on the other errors. In particular no
inverse of the unfloored massless Dirac matrix was used.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
