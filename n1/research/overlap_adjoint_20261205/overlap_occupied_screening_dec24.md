# The adjoint screening sum with one thermal direction

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C16. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use the [stationary rows](overlap_occupied_stationary_dec24.md)
through **2758e3513f5884252e8d860a0f40b16b4f212a59**.
The argument follows [November §121, pp. 985–989](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02)
with one adjoint Majorana field, equal gauge and spin mesh
spacings, and the original thermal twist. We prove a bound
on the **sum** of the increments, uniformly in its length.

## 1. The physical mesh response

Write $n=n_s$, $V=n^4$, $q=2\pi/n$ and take
$X=\mathrm i\sigma_3$ with the third Pauli matrix.
Then $-\operatorname{Tr}(X^2)/2=1$.
On the complexified adjoint representation
$T=-\mathrm i\operatorname{ad}X$ has eigenvalues $0,2,-2$,
so $\operatorname{Tr}(T^2)=8=C_A$. Use $P=P_M$ and the
stationary graph $C_s$ on antiperiodic time, periodic space.
The stationary action for the physical bra near identity is
$$
 \begin{aligned}
 A&=P_+(1+C_s)P,\qquad H=AA^\dagger+1-P_+,\\
         I_s-\log|\langle\Omega_+,\bigwedge(1+C_s)\Psi_P\rangle|
                    &=I_s-\tfrac12\log\det H .                       \tag{1}
 \end{aligned}
$$
The two ranks agree at identity, and locally by continuity.
The thermal momenta have $p_0\in q(\mathbb Z+1/2)$ and
the three other components in $q\mathbb Z$ modulo $2\pi$.
Thus the free symbol on plus spin is invertible in (1):
$H_0|_+=1/(1+|v_M|^2)$ and the pole of $v_M$ is avoided.
The factor $1/2$ in (1) comes from the Gram determinant
of **one** occupied compression. The ket is the one from
[occupied words (2)](overlap_occupied_words_dec24.md),
so there is no further square root.

Let $\Pi_s^f(k)$ be the sum of Hessians of (1) at identity
on the two potentials with only direction-$1$ component,
$X\cos(k\cdot x)$ and $X\sin(k\cdot x)$. For the lattice
unit momentum directions $e_\mu$ put
$$
                      J_s=\frac{\Pi_s^f(qe_0)}{Vq^2}.
$$
The longitudinal test $\Pi_s^f(qe_1)$ is zero. Both
potentials are periodic gradients in this case, and
gauge invariance kills them at a zero of the first
derivative. The first derivative vanishes by color invariance.

## 2. First variation and the two-phase trace

Use $r=|p|$, $\omega=p/r$ and $D_\mu=\mathrm i P_+\gamma_\mu$,
as in §121. For the smooth column $M\theta_M=1$.
By [bands (4)](overlap_occupied_bands_dec24.md), near zero
$$
 A_0(p)=\tfrac12\sum_{\substack{\mu\\\mathrm{axes}}}p_\mu D_\mu
               \otimes 1+O(r^2),\qquad
 H_0(p)^{-1}|_+=4/r^2+O(r^{-1}).                                   \tag{2}
$$
All error bounds in this note are uniform in period, starting
cutoff and level, at fixed $L$. The estimates at the pole also
hold with up to three momentum derivatives, losing at most
one inverse power per derivative, by the common analytic strip
for $P_M$ and the lower bound $H_0|_+\ge c r^2$.
On the rest of the cube the inverse and its first three
derivatives are bounded.

For the complexified potential $X e^{\mathrm i k\cdot x}$
in direction 1 write $V(k,p)$ for the first variation of
$A$ from $p$ to $p+k$. The differentiated kernels have
bounded momentum derivatives of every fixed order.
For finite tori one obtains a continuation by lifting paths
from an endpoint and using the corresponding offsets for
all differentiated links. The spin sign is included by
the thermal character on the lifted wave. The row bounds
of stationary §§3–5 sum all the fixed path moments. This
gives the physical matrix elements at the mesh points,
without assuming any Ward identity between mesh points.

At $p_*=(q/2,0,0,0)$ the infinitesimal site gauge of
momentum $q e_1$ gives
$$
 (1-e^{\mathrm i q})V(qe_1,p_*)=
      (1\otimes\mathrm i T) A_0(p_*)
                 -A_0(p_*+qe_1)(1\otimes\mathrm i T).
$$
By (2) the right side is
$-\mathrm i q D_1\otimes T/2+O(q^2)$. The common derivative
bounds therefore give
$$
                  V(k,p)=D_1\otimes T/2+O(r+q),
                        \qquad |k|\le q .
$$
In particular the graph variation is included. Varying both
factors in $AA^\dagger$, the leading vertex for $k=q e_a$ is
$$
       \tfrac14(2p_1 P_++qD_aD_1^\dagger)\otimes T .                 \tag{3}
$$
Here $a$ labels one of the two external axes $0,1$.
This follows from $D_\mu D_\nu^\dagger+D_\nu D_\mu^\dagger
=2\delta_{\mu\nu} P_+$ in the Euclidean axis metric.
The remainder in (3) costs $C(r+q)^2$, and its first
and second derivatives in the signed external momentum
cost $C(r+q)$ and $C$ for $r\ge 3q$, by the bounded
derivatives of the factors. The same statements hold
at negative signed momentum.

For a real wave the Hessian of the determinant term in
(1) is
$$
       \tfrac12\operatorname{Tr}
        (H^{-1}\dot H H^{-1}\dot H-H^{-1}\ddot H).
$$
The cosine and sine add the two opposite transfers, each
with weight $1/4$ in the first trace. The principal part
for a single transfer, before this weight, is
$$
 B_a(p,q)=2\operatorname{Tr}(T^2)
   \frac{4p_1^2+q^2+4\delta_{a1}p_1q}{r^2|p+qe_a|^2}.                \tag{4}
$$
Indeed the trace over plus spin of the product of the
numerator matrix of (3) and its adjoint is twice the
numerator polynomial. The factors $4$ from the two
inverses cancel the two vertex denominators. There is
one matter site for each gauge site, and the shift is
$q e_a$, including in the time direction.

## 3. The coefficient of the logarithm

In $r\ge 3q$ take the even transverse difference.
Expanding $(r^2+2p_a q+q^2)^{-1}$ through degree two
gives
$$
 \begin{aligned}
 &\frac{B_0(p,q)+B_0(p,-q)-B_1(p,q)-B_1(p,-q)}{4q^2}\\
 &\qquad=\frac{\operatorname{Tr}(T^2)}{r^4}
       \big(16\omega_1^2\omega_0^2-16\omega_1^4+8\omega_1^2\big)
           +O(q r^{-5}).                                           \tag{5}
 \end{aligned}
$$
The error follows by the third derivative bound on the
degree-minus-two fraction. Replacing at least one principal
inverse or vertex by its error gains one power of $r$
in the product. Its second external derivative thus costs
$C r^{-3}$. The terms at zero cancel between directions
and the first derivatives cancel between signs. For the
second trace the two-wave vertex has bounded second momentum
derivatives and the single inverse is fixed at $p$, giving
$C r^{-2}$ after the subtraction. The local $I_s$ has
bounded response per site after the same subtraction by
its second moments. These estimates also include terms
where both derivatives land on the same link.

There are at most a constant number of mesh sites in
$r<3q$. At each, both $|p|$ and $|p\pm q e_a|$ are at
least $q/2$ on the torus, and the first vertices cost
$Cq$. Both traces divided by $q^2$ cost at most $Cq^{-4}$
per such site, compensated by $1/V$. In the other cells,
at radius between $R$ and $2R$, the normalized mesh
mass is at most $C R^4$. The two errors $C r^{-3}$
and $Cq r^{-5}$ therefore sum to a bounded quantity
by dyadic summation. Replacing the leading sum by the
integral has error bounded the same way, since its first
derivative costs $C r^{-5}$ and cell diameter is at most
$2q$. Altering the inner radius by a fixed factor has
bounded integral cost.

The rotation averages of $\omega_1^2,\omega_1^4,
\omega_1^2\omega_0^2$ on the unit three-sphere are
$1/4,1/8,1/24$. For example the last two are in the
ratio three to one by a rotation through $\pi/4$, and
the square of the sum of the four coordinate squares
is one. The coefficient of $\log n$ is
$$
        \frac{2\pi^2}{(2\pi)^4}\,8
           \left(\frac{16}{24}-\frac{16}{8}+\frac84\right)
              =\frac{2}{3\pi^2}.
$$
Consequently
$$
                 \left|J_s-\frac{2}{3\pi^2}\log n_s\right|\le C_L .  \tag{6}
$$
This use of the spherical average is in the integral
after estimating the mesh error. The physical mesh
has only one antiperiodic direction.

## 4. Adding the increments before taking absolute values

At the stationary fine field the bra identity factors
the fine overlap exactly into the scalar $\lambda$ and
the coarse overlap of the transferred graph.
Consequently [stationary (1)](overlap_occupied_stationary_dec24.md)
identifies the fine response with the coarse response
plus the extracted unit kinetic term, up to the thermal
errors there. Inserting an error in $C_s$ into (1) and
taking two derivatives costs at most $C_L V n^6 e^{-c_L n}$
by $\|H_0^{-1}\|\le C n^2$, the product rule and the
two trace formulas. The zeroth-order graph mismatch
actually vanishes. After division by $V q^2$ the error
remains exponentially small. The second variation of
the stationary interpolation drops out by vanishing
of the first derivative, and a linear gradient drops
out by gauge invariance.

For the linear stationary field use (8.15) and Theorem
8.1. The centered representative at $q e_0$ preserves
the polarization: the longitudinal coefficient is zero
because the input has only component 1 and the difference
in direction 1 vanishes. The remaining matrices on this
input are diagonal in the link index. Write $w_l$ for its
amplitudes at $p_l=(qe_0+2\pi l)/L$ on the finer lattice.
The principal amplitude obeys $|w_0-1/L|\le C_L q$.
All the others satisfy $|w_l|\le C_L q^2$ by the alias
zeros in Theorem 8.1. Different aliases give distinct
translation characters. The two real phases select
conjugate waves, hence only equal aliases survive:
$$
 \Pi_s^f(qe_0)+u_{f,s} V q^2 k_s
    =\sum_{\substack{l\in(\mathbb Z/L)^4\\\mathrm{aliases}}}
                   |w_l|^2\Pi_{s+1}^f(p_l)
            +O_L(V q^2 e^{-c_L n}) .                               \tag{7}
$$
The two-phase unit kinetic response divided by $Vq^2$
is $k_s=1+O_L(q)$ by $\widetilde H_0(0)=1$.
The absolute response per fine site at any alias is at
most $C_L(1+\log(L n))$. Indeed the first two operator
variations in a unit plane wave are bounded by local
summability, and the squared Hilbert–Schmidt norm of
the inverse divided by volume is bounded by the mesh
sum of $C(1+r^{-4})$. Cauchy–Schwarz in the two-inverse
trace proves the bound.

After dividing (7) by $Vq^2$, the nonprincipal terms
therefore cost at most $C_L q^2(1+\log(Ln))$.
Since $V_{s+1}q_{s+1}^2=L^2 Vq^2$ and
$L^2 |w_0|^2=1+O_L(q)$, (6) and the single-step bound
on $u_{f,s}$ give
$$
                |J_s+u_{f,s}-J_{s+1}|
                       \le C_L(1+\log n_s)/n_s .
$$
The right side sums geometrically with a linear numerator.
For every interval $i\le s<i+j\le N$, (6) at just the
two endpoints now gives
$$
       \boxed{\displaystyle
        \left|\sum_{\substack{i\le s<i+j\\\mathrm{levels}}}u_{f,s}
                      -j\,\frac{2}{3\pi^2}\log L\right|\le Z_L .}    \tag{8}
$$

## 5. Gauge contribution and the trial centers

Theorem 9.1 of the same manuscript applies to the gauge
history of stationary §1. Start the gauge loop row at zero,
leaving the fixed bare collar in the separate terms there.
The output loop radius in (9.4) is at most
$C_J L^4+C_J L^{-2}\Upsilon$. Choose $C_J L^{-2}\le1/2$
and $\Upsilon\ge\max(1,2 C_J L^4)$ once. The kinetic error
$d_g$ of that theorem is independent of this radius and
can be fixed before $L$. Here $u_{g,s}$ is the period-limit
coefficient in that theorem. The finite-period quadratic
test on two unit waves retains a separate per-site
error bounded by $C_L\Upsilon e^{-c_L n_s}$. The centers
use the period-limit prescription. In the fundamental
metric used here it gives
$$
       \left|u_{g,s}+\ell\right|\le d_g,\qquad
          \ell=\frac{11}{3\pi^2}\log L .
$$
For a proposed terminal value $x$ take the stationary centers
$c_0=x$, $c_s=x-\sum_{0\le j<s,\,\mathrm{levels}}(u_{g,j}+u_{f,j})$.
By (8)
$$
   \left|c_s-x-s\,\frac3{\pi^2}\log L\right|\le s d_g+Z_L ,
           \qquad \frac{\ell-2\log L/(3\pi^2)}{\ell}=\frac9{11}.
$$
Choosing $d_g\le 3\ell/44$ and $x\ge 8 Z_L$ yields
$$
                   \tfrac34(x+s\ell)\le c_s\le\tfrac32(x+s\ell).
$$
This positions the stationary history in the trial range of
(120.4). The per-step uncertainty $d_g$ has not been summed
as a bounded endpoint error. No solution of the full
nonlinear tuning or vacuum problem follows without control
of the integrated corrections.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
