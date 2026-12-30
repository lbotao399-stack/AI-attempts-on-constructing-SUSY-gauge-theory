# What one extra bilinear selects

Use the conventions of [the window proof](WINDOWS.md), including $Y=\varphi/c$, $c^2=\xi\ne0$. The statements concern separated tests.

## A finite identity and its error

Insert $1+Y_*$ once, using a spare time cell with unit integral. If $A(z,z_*)=A_0+z_*A_*$, set $A^+=A_0+A_*$. Charge makes $A_*(0)=0$ exactly. The divisor remains the original integrated vacuum even on histories with a zero empty coefficient. For a set $B$ of ordinary labels the new moment is
$$
 m_B^+=m_B+m_{B\cup\{*\}}
   =\begin{cases}
      m_B & |B|\ \text{even},\\
      m_{B\cup\{*\}} & |B|\ \text{odd}.
     \end{cases}                                                     \tag{1}
$$
Only one summand can survive. Thus the new moment error is at most the original maximum error on the needed even sublists. At orders four through six these require at most six labels, since the odd word of length seven is zero. Changing $c$ to $-c$ reverses the sign selection, with the corresponding change of normalization of ordinary slots.

Let $K=\log A$ and, as polynomials in the remaining sources, write $K=K_0+z_* K_*$. Then $K_*=A_*/A_0$ and $K_*(0)=0$. It follows that
$$
 [I]\log A^+=K_I+
 \sum_{\substack{\pi\in\mathcal P(I)\\|B|\ {\rm odd}\ \forall B\in\pi}}
 (-1)^{|\pi|-1}(|\pi|-1)!\prod_{B\in\pi}K_{B\cup\{*\}}.               \tag{2}
$$
Indeed $\log A^+=K_0+\log(1+K_*)$. The products in (2) arise only on taking this last logarithm. No physical word has repeated copies of the spectator. Likewise, with $A=e^W R$ and the same decomposition in $z_*$,
$$
 A^+=e^{W_0}(R_0+R_*+W_*R_0),\qquad T_I^+=[I]\log A^+-[I]W_0 .       \tag{3}
$$
This verifies [110, (12)](../110/PROOF.md#L130). It would be incorrect to drop the mixed term or to conclude that the terminal remainder vanishes at fixed positions from a vanishing full cumulant.

Here is a quantitative replacement for the sign estimate in [110, (11)](../110/PROOF.md#L122). Put $e_B=m_B^+-1$, $e_\varnothing=0$, and
$$
 b_B=\sum_{\varnothing\ne S\subseteq B}(-1)^{|B|-|S|}e_S .
$$
Multiplying $A^+$ by $\exp(-\sum_i z_i)$ produces the body-one series with nonempty coefficients $b_B$. Its logarithm agrees with the original one in every degree $k\ge2$. Thus, if $|e_B|\le t$ for all nonempty $B\subseteq I$,
$$
 \begin{aligned}
 |K_I^+| &\le Q_k(t)
 =\sum_{\pi\in\mathcal P(I)}(|\pi|-1)!\,t^{|\pi|}
                              \prod_{B\in\pi}(2^{|B|}-1),\\
 |K_I^+-b_I|&\le Q_k(t)-(2^k-1)t .
 \end{aligned}                                                        \tag{4}
$$
The bound for $|K_I^+|$ is sharp for unrestricted parity tables. Set $e_B=(-1)^{|B|+1}t$ in (1), assigning the corresponding even moment for each distinct $B$. Each $b_B$ then has sign $(-1)^{|B|+1}$ and maximal magnitude. All terms of the cumulant have the same sign. This is an algebraic extremizer. It need not come from a positive state.

For direct use the coefficients of $Q_k$ in ascending powers of $t$ are as follows.

| $k$ | $t$ | $t^2$ | $t^3$ | $t^4$ | $t^5$ | $t^6$ |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 4 | 15 | 55 | 36 | 6 | 0 | 0 |
| 5 | 31 | 285 | 410 | 180 | 24 | 0 |
| 6 | 63 | 1351 | 3780 | 3270 | 1080 | 120 |

## The unweighted tail

For each fixed placement (1) tends to one on every sublist, since $v/c$ has square one and mean zero. Hence $\log A^+$ tends coefficientwise to $\sum_i z_i$. All connected responses with at least two ordinary labels tend to zero. The selected one-point value in original units tends to $c$.

The necessary uniform upper bound for summable weights follows from **Limits** 289–324, 590–609 and 645–690. There is one occupied label per nonempty cell, at most seven such cells, with fixed norms, spacings, vectors and margins. The product bound for these cells is independent of their relative locations **at the cutoff limits**. For each period take the maximum cutoff onset over its finitely many tuples and sublists, allowing one extra unit of error. Equations (1) and (4) of [the window proof](WINDOWS.md) then give an eventual common bound on both cumulants. This step uses no finite-cutoff reflection positivity. On a fixed finite window use the pointwise limits, and on the complement use the common bound times the tail of any summable weight. The same argument works for $K-p_k$. Finite sums at fixed period have inner limits, so the weighted conclusion holds both in the iterated sense and in (1) of the window proof.

For the unweighted sum $\sum_{X_i}|K_I^+|$, convergence to zero is equivalent to the following ordered tightness condition. For every $\epsilon>0$ some finite $F\subset\mathbb Z^D$ has $\sum_{X_i\setminus F}|K_I^+|<\epsilon$ eventually. Necessity follows by domination by the full sum. For sufficiency add the vanishing sum on $F$. By (3) and exponential tightness of the scalar, the same **tail condition** can be imposed on $T_I^+$ instead. It implies an eventual bounded absolute terminal sum. No zero limit of that sum is implied.

In particular $\sum_{X_i}Q_k(t_x)\to0$ is sufficient using only the even moments in (1). The simpler condition $\sup_{X_i}t_x=o(M^{-D})$ suffices as well. If only $\sum_{X_i}t_x^2\to0$ is known, the second line of (4) shows that unweighted exchange holds exactly when $\sum_{X_i}|b_I(x)|\to0$. Indeed the maximum error then tends to zero, and the sum of the terms of degree at least two vanishes. [The rare-event example](EXAMPLES.md#a-bounded-sign-sum-can-lose-all-its-mass-at-infinity) shows that $O(M^{-D})$ alone can leave a nonzero sum. None of these quantitative hypotheses has been established here for the physical torus.

## A positive state after one further limit

There is a stronger interpretation on the reconstructed theory under the same **Sectors** and **Descent** hypotheses. On the invariant space let $s=v/c$. It is real almost everywhere with values $\pm1$, even when $c$ is complex. By **Sectors** 74–101, 128–148, 229–249 and 379–384, its lift $\widehat s$ is a self-adjoint unitary in the commutant, with vacuum mean zero. Put
$$
 P_c=(1+\widehat s)/2,\qquad
 \Omega_c=\sqrt2\,P_c\Omega,\qquad
 d\mu_c=2\,\mathbf1_{\{v=c\}}\,d\mu .
$$
Then $\|\Omega_c\|=1$. On the local polynomial domain or for products of the bounded slab operators, the vector state is
$$
 \omega_c(B)=\langle\Omega_c,B\Omega_c\rangle
            =\langle\Omega,(1+\widehat s)B\Omega\rangle
            =\int\omega_\lambda(B)\,d\mu_c(\lambda).                \tag{5}
$$
The projections preserve the common domain and commute with these operators. Positivity follows from $\omega_c(B^*B)=\|B\Omega_c\|^2$. The state agrees with (1) in the limit for separated chiral products. A **fixed** local spectator need not implement (5) on other fields.

For an implementation by a displaced spectator choose a unit-integral product test in the earliest open Euclidean slab of width $\varepsilon$, with the margins and dimensions of **Operators** 293–306. Let $L=\mathbf O(\varphi;f_*)/c$ be the bounded slab operator of **Sectors** (1a), $E$ the invariant projection, and $L_x=U(0,\ell x) L U(0,\ell x)^*$. For a fixed later word, take $B$ to be the ordered product of bounded slabs with the appropriate heat intervals. All supports stay separated. The two terms of the finite linear experiment first converge by **Limits** to
$$
 \langle\Omega,B\Omega\rangle+\langle\Omega,L_x B\Omega\rangle.
$$
Here the empty first slab can be omitted from the first matrix element by vacuum invariance. The slab formula and decomposed vacuum give $ELE=s$ on $E\mathcal H$ (**Sectors** 60–67, 366–367, 448–456). Thus $EL^*\Omega=\widehat s\Omega$. By the weak spatial translation limit of **Sectors** 287–303,
$$
 \lim_{|x|\to\infty}\langle U(0,\ell x)L^*\Omega,B\Omega\rangle
 =\langle\widehat s\Omega,B\Omega\rangle .
$$
Adding the first term gives (5). The order is cutoff, period, then spectator distance. This proves the state interpretation for the indicated ordered Euclidean tests without interchanging a moving spectator with a regulator limit. On the reconstructed real-time local algebra the corresponding matrix-element statement follows directly from **Sectors** (3) with a compact unit-integral smear.

One can also average the spectator over a finite set $F$ of $m$ distinct spatial cells. The finite experiment still uses one linear insertion and the same vacuum. In the reconstructed theory put $\psi=(1-E)L^*\Omega$ and
$$
 g(h)=\langle\psi,U(0,\ell h)\psi\rangle
     =\langle\Omega,L L_h^*\Omega\rangle-1 .
$$
This is a reflected two-point quantity, and $g(h)\to0$. The error against (5) is at most $\|B\Omega\|\sqrt{G_F}$, where
$$
 0\le G_F=\left\|m^{-1}\sum_{x\in F}U(0,\ell x)\psi\right\|^2
 =m^{-2}\sum_{x,y\in F}g(y-x)
 \le \frac{(2a+1)^3}{m}g(0)+\sup_{\|h\|_\infty>a}|g(h)|.
 \tag{6}
$$
For integer $a\ge0$ each cell has at most $(2a+1)^3$ close partners. Use Cauchy–Schwarz for them, then first increase $a$ and then $m$. This gives a norm approximation to the projected bra on arbitrary growing sets of distinct cells **after** the two limits. The bound is on tests with bounded $\|B\Omega\|$. It does not pay an expanding absolute sum over all followers.

**A reflected approximation with a controlled normalization error.** To obtain positive forms already at the reconstructed finite-average stage, put
$$
 \Omega_F=2^{-1/2}\left(1+m^{-1}\sum_{x\in F}L_x^*\right)\Omega .
$$
The difference $\Omega_F-\Omega_c$ lies in $(1-E)\mathcal H$ and has squared norm $G_F/2$. Hence
$$
 \|\Omega_F\|^2=1+G_F/2,\qquad
 \big|\langle\Omega_F,B\Omega_F\rangle-\omega_c(B)\big|
 \le \big(\sqrt{2G_F}+G_F/2\big)\|B\|
$$
for every bounded $B$, by expanding the two cross terms and the quadratic error. For ordered slab words, the expression on the left before subtraction is obtained using the finite sum of tests with an early averaged spectator and a late reflected adjoint, each optional, with overall coefficient $1/2$. The adjoint uses the reflected profile and conjugated normalization of **Operators** 293–299. An omitted exterior slab acts on the vacuum by the identity. For each fixed $F$ these are separated finite tests with the same original vacuum divisor, so **Limits** supplies their ordered limits. The empty reading tends to one as $m\to\infty$. This two-sided approximation is positive by its vector formula in the reconstructed theory. Only the linear experiment (1) guarantees exact unit empty reading at the finite regulators.

## When is a sign a pure sector?

For $A$ in the reconstructed local polynomial algebra put $z_A=EAE$ in the representation on invariant vectors. Applying the same weak translation limit to $A\Omega_c$ gives
$$
 \lim_{|\mathbf x|\to\infty}
 \big(\omega_c(A^* A_{(0,\mathbf x)})-|\omega_c(A)|^2\big)
 =\|EA\Omega_c\|^2-|\omega_c(A)|^2
 =\int |z_A-\omega_c(A)|^2\,d\mu_c.                               \tag{7}
$$
The span of $EA\Omega$ is dense in $E\mathcal H$ by **Sectors** 224–227. Multiplication by $P_c$ gives density of the corresponding $EA\Omega_c$ in $P_c E\mathcal H$. Thus (7) vanishes for every such $A$ exactly when $P_c E\mathcal H$ is one-dimensional, equivalently when the conditional measure is supported on one atom up to null sets. In that case **Sectors** Theorem 3 supplies the individual irreducible sector. If there is a nontrivial split within the sign, some local polynomial detects it by (7). Separated chiral words alone cannot distinguish such a split. This explains why sign reconstruction by itself establishes neither a unique sector within that sign nor a rate in the finite-box tail criterion.
