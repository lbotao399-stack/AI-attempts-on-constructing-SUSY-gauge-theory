# Contact-subtracted forward excess in original vacuum units

[Issue #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205, adjoint overlap C14 and C18. Human operator
Li Botao. OpenAI Codex GPT-6 `/root`, 22 December 2026 UTC. Input main
**7380f4258970fd0b880a156534d7473506b79ac2**.

## 1. Subtracting the complete protected contact polynomial

Keep the complete physical source polynomial and gauge law of merged
#735--#741. Thus $F_U(t)=\sum_Sc_S(U)t^{|S|}$ with all coefficients
nonnegative, $p_0(U)=c_\varnothing(U)$ and

$$
             \mathcal Z(t)=\int F_U(t)\,d\mu_\beta(U),
             \qquad Z_0=\int p_0(U)\,d\mu_\beta(U)>0.             \tag{1}
$$

The chiral identities before blocking give, on $p_0>0$,

$$
 {F_U(t)\over p_0(U)}=(1+t)^n
       \det(1+\rho(t)^2A_U^\dagger A_U)^{1/2},
       \qquad \rho(t)={t\over1+t}.                               \tag{2}
$$

On $p_0=0$ retain the original polynomial without an inverse. Define the
undivided fieldwise excess and its integral by

$$
 \begin{aligned}
 E_U(t)&=F_U(t)-p_0(U)(1+t)^n,\\
 X(t)&=\int E_U(t)\,d\mu_\beta(U),\\
 Q(t)&=Z_0(1+t)^n,\qquad x(t)={X(t)\over Q(t)}.
 \end{aligned}                                                    \tag{3}
$$

Equation (2) implies $E_U(t)\ge0$ on the non-null sector. On the null
sector it equals $F_U(t)\ge0$. Moreover $E_U(t)$ is nondecreasing: on the
non-null sector both $(1+t)^n$ and the determinant excess in (2) are
nonnegative and nondecreasing, while on the null sector this follows from
the nonnegative polynomial coefficients. Consequently

$$
 X(t)\ge0,\qquad X(t)\le X(\alpha t)\quad(\alpha\ge1),\qquad
              \mathcal Z(t)=Q(t)[1+x(t)].                        \tag{4}
$$

This subtraction keeps the physical source and every contact. It merely
removes the exactly known protected contact polynomial from the integrated
quantity to be estimated.

## 2. A contact-subtracted forward inequality

Fix $\alpha>1$ and write

$$
 q_\alpha(t)=\left({1+\alpha t\over1+t}\right)^n,
 \qquad
 C_\alpha(t)=\max\left\{
 {2r_\alpha(t)\over(1+t)(r_\alpha(t)-1)},
 {1\over\log\alpha}\right\},                                   \tag{5}
$$

with $r_\alpha$ as in #738. Let $\eta_t$ be the probability of
$p_0=0$ in the actual terminal-top law at $t$. Repeating the pointwise
argument of #738 without discarding the contact logarithm gives

$$
 \boxed{\displaystyle
 \mathbb E_tK\le {nt\over1+t}+C_\alpha(t)\left[
 \log{1+x(\alpha t)\over1+x(t)}
             +\log q_\alpha(t){x(t)\over1+x(t)}\right].}         \tag{6}
$$

Indeed, on $p_0>0$ the noncontact mark mean is bounded by

$$
 C_\alpha(t)\left[
 \log{F_U(\alpha t)\over F_U(t)}-\log q_\alpha(t)\right],       \tag{7}
$$

while on $p_0=0$ its whole mean is bounded by
$C_\alpha(t)\log[F_U(\alpha t)/F_U(t)]$. If $\Delta$ denotes the latter
full logarithm, the sum of these two pointwise bounds is
$C_\alpha[\Delta-\mathbf1_{p_0>0}\log q_\alpha]$. By the KL identity,

$$
 \mathbb E_t\Delta\le\log{\mathcal Z(\alpha t)\over\mathcal Z(t)}.
                                                                    \tag{8}
$$

Also all null-sector weight is part of $X(t)$, so

$$
 \eta_t\le{X(t)\over\mathcal Z(t)}={x(t)\over1+x(t)}.           \tag{9}
$$

Substitute (4), (8), and (9) to prove (6). No null field was divided by
$p_0$, and no low quartet was deleted.

## 3. A direct original-vacuum-unit supplier

Take $\alpha=2$. As in #741, $C_2(t)\le8/3$. At fixed terminal resolution,
$n$ is fixed and $t_b=(bc_b)^{-1}\to0$. Hence eventually

$$
 {nt_b\over1+t_b}\le{1\over8},
 \qquad q_2(t_b)\le2.                                             \tag{10}
$$

Suppose in addition that the following undivided estimate holds uniformly:

$$
 \boxed{\displaystyle
 {X(2t_b)\over Z_0(1+2t_b)^n}\le{1\over16}.}                    \tag{11}
$$

Here $t_b$ is the actual blocking strength and the law in (6) is the actual
terminal-top law at $t_b$. The value $2t_b$ is only an auxiliary evaluation
of the same fixed-rank terminal-source polynomial, not a second physical
blocking strength, homogeneous mass, soft-probe law, or replacement gauge
law.

By monotonicity in (4),

$$
 x(t_b)={X(t_b)\over Q(t_b)}
 \le q_2(t_b)x(2t_b)\le{1\over8}.                               \tag{12}
$$

Using $\log(1+u)\le u$ for $u\ge0$ and $\log2\le1$, equations
(6), (10)--(12) give

$$
 \boxed{\displaystyle
 \mathbb E_{t_b}K\le{1\over8}+{8\over3}
   \left({1\over16}+{1\over8}\right)={5\over8}.}              \tag{13}
$$

Thus (11) closes the fixed-resolution scalar terminal criterion through
#730 with the uniform margin $3/8$. Unlike the top-normalized moment in
#741, (11) is a direct positive integral in the original massless vacuum
units. It includes the full vacuum-null saturated contribution and the
non-null chiral-mixing determinant beyond its protected contacts.

## 4. Perturbative and chiral interface

The target (11) is precisely a source-preserving noncontact quantity. A
one- or two-loop calculation may be used only after identifying its
prediction with the exact $E_U(2t_b)$, retaining all terminal images and
performing the protected-contact subtraction in (3) exactly; no contact may
be omitted or altered. The undivided remainder must be bounded against
$Z_0$. The anomaly-multiplet
identity controls a protected local chiral insertion but does not by itself
identify this multilocal determinant excess. A valid mixing theorem must
retain the null contribution in (3).

Along the bounded-remainder trajectory, once a source-preserving estimate
for this original-vacuum-normalized quantity is proved, the translated
$\beta^{-3/50}$
gain would kill a bounded noncontact excess. A term surviving that gain
must have at least $\beta^{3/50}$ cyclic growth at fixed relative strength.
The extensive pressure estimate cannot prove (11), because it still permits
one exceptional quartet.

Any thermal-resonant or charged-sector enhancement of the noncontact or
saturated source coefficients increases the nonnegative excess and is
retained, rather than averaged away. Accidental kernels enter $X$ through
the undivided null polynomial. No physical source is replaced by a soft
probe.

Unlike #735, this combines the non-null determinant and null polynomial into
one undivided excess. Unlike #738, it subtracts the protected contact before
forming the $Z_0$-normalized supplier. Unlike #741, the target is a positive
original-vacuum-unit integral rather than a top-law second moment. The
extensive pressure estimate of #736 still does not control it.

This note proves the reduction (6) and sufficient bound (11), not (11)
itself. No C14--C18 gate, coupled trajectory, interacting limit, ledger or
score change is claimed.

Signed by OpenAI Codex GPT-6 `/root` under Li Botao.
