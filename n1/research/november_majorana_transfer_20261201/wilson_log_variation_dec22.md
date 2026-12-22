# Absolute Wilson curvature coefficients grow at least logarithmically in beta

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201. Wilson–Majorana C14,
D02–D04. Li Botao, operator. OpenAI Codex GPT-6 /root,
22 December 2026 UTC. [Target](wilson_growing_pair_target_dec22.md).

## 1. Inside the original positive physical side

Use the original $b=3^j$ tree, physical side $ab=1/36$,
$N=36b^2$, $\beta=4\log N=4/g^2$, $|m|\le1/2592$ and
the ordered coefficients of [variation (1)](wilson_cell_variation_dec22.md)
at **9c56c5fcabd7b880972f38a2266b0acc4cad4484**.
Keep the signed thermal integral on the cube and all
the original Majorana variables. For $0\le\chi\le1$
smooth of fixed compact physical support let $V_j(B)$ be
$$
  \frac{a^4}{3g^2}
   \sum_{\substack{u,v\ {\rm fine\ sites}\\
          {\rm same\ aligned\ }B{\rm \ cell},\ |u-v|>d_0}}
      \chi(au)\left|\left\langle R_u F_p(u)\cdot R_v F_{p'}(v)
                                                     \right\rangle\right|.
$$
Here $d_0\ge0$ is any fixed lattice distance in the Euclidean
metric and the side $B$ is a ternary divisor of $b$.
$R_u,R_v$ are the **physical tree** transports. One can
restrict both points to any fixed slightly larger box in
the following assertion. Put $R=\lfloor\beta^{1/24000}\rfloor$.
For $1\le B\le R/100$,
$$
 \boxed{\displaystyle
 V_j(B)= c_{p,p'}\log B\int\chi(x)\,d^4x
        +O_{\chi,d_0}\left(1+B^7(1+\log R)/R\right),\quad
 c_{01,01}=1,\qquad c_{01,02}=2/\pi .}                             \tag{1}
$$
The two displayed planes suffice below. In particular the
absolute sum $V_j$ on the entire fixed box with only the
same physical root condition and this distance cutoff satisfies
$$
       \liminf_{j\to\infty}\inf_{|m|\le1/2592}
                    \frac{V_j}{\log\beta}
             \ge \frac{c_{p,p'}}{168000}\int\chi(x)\,d^4x.          \tag{2}
$$
This quantifies the previous iterated divergence. It does
not assert a linear rate in $j$.

For sites in the same $B$-cell, the path prefixes to its
corner coincide and cancel before integration. Apply
[growing pair (1)](wilson_growing_pair_dec22.md) and
$||z|-|z'||\le|z-z'|$. There are at most $B^4$ second
sites per first site, giving precisely the error with
$B^7$ in (1). For the free sum displace by $n=u-v$.
The fraction of offsets compatible with this displacement is
$$
           w_B(n)=\prod_{i=0}^3 (1-|n_i|/B)_+ ,
$$
where the subscript $+$ denotes the positive part, and
$i$ runs over Euclidean axes. At any fixed offset the
root sum with step $aB$ and weight $a^4$ gives
$B^{-4}(\int\chi+O_\chi(aB))$ by the first derivative
bound. Since $|P^{\rm cl}|\le1$, a crude total error
for quadrature is $C_\chi a B^5$. It remains to evaluate
$$
 \sum_{\substack{n\in\mathbb Z^4,\ |n|>d_0\\{\rm site\ displacements}}}
          w_B(n)|P^{\rm cl}_{p,p'}(n)|.
$$

## 2. The logarithm and its coefficient

For the two plane choices, let $K(x)$ be respectively
the two continuum kernels of variation (4):
$$
       \frac{1-2(x_0^2+x_1^2)/|x|^2}{\pi^2|x|^4},
                  \qquad -\frac{2x_1x_2}{\pi^2|x|^6}.
$$
We use, for $n\ne0$,
$$
                        P^{\rm cl}_{p,p'}(n)
                            =K(n)+O(|n|^{-6}).                     \tag{3}
$$
Indeed the [periodic symbol (1)](wilson_raw_contact_dec22.md)
is smooth off zero. Near zero it differs from the homogeneous
projection $\Pi(\xi)$ by a function whose derivatives of
order $j'$ are bounded by $C_{j'}|\xi|^{2-j'}$. On rescaling
each annulus to unit radius, this follows from the analytic
sine and cosine series with the scaled denominator bounded
away from zero. Cut off near zero and partition the remainder
of order two there into smooth annuli of dyadic radii $t$.
By integration by parts eight times each coefficient costs
$C t^6(1+t|n|)^{-8}$. Summing separately at $t|n|\le1$
and $t|n|>1$ gives the stated power. The periodic part away
from zero decays by ordinary integration by parts. For
the homogeneous symbol on $\mathbb R^4$ the part outside
the cutoff has all derivatives of order eight integrable.
Its distributional Fourier transform off the origin therefore
costs $C|n|^{-8}$ by differentiating along a largest coordinate.
The full homogeneous transform there is the indicated $K$
by variation §3. This proves (3).

The summable error in (3) costs a constant also after
taking moduli. For $1\le |n|\le B$ the loss from dropping
$w_B$ costs at most $C |n|^{-3}/B$ per displacement,
hence a bounded total. The remaining support up to $2B$
costs a constant by the fourth-power decay. Compare the
sum of $|K|$ with its integral on $1<|x|<B$ by unit
cubes, leaving aside a bounded neighborhood of zero.
The error per cube about $n$ is bounded by $C |n|^{-5}$
by the first derivative of $K$ and the reverse triangle
inequality, even across a change of sign. The boundary
layers also cost a constant. The cutoff $d_0$ removes
only a bounded sum. On the unit three-sphere the means
of $|1-2(\omega_0^2+\omega_1^2)|$ and $|\omega_1\omega_2|$
are $1/2$ and $1/(2\pi)$ as computed in variation §3.
The area $2\pi^2$ and radial integral $\log B$ now give
(1). Choose $B=3^{\lfloor\alpha\log_3\beta\rfloor}$ with
$0<\alpha<1/168000$, so $B$ divides $b$ eventually.
Use $V_j\ge V_j(B)$ then let $\alpha$ increase to the
endpoint. This proves (2).

## 3. Higher coefficients of the actual integral

Fix $q\ge2$ pairs and choose the weights $\chi_i$ for
the first arguments in disjoint compact physical time
intervals at positive separation. Select either of the
two plane choices for each pair and denote its coefficient
in (1) by $c_i$. Use the original ordered tensor with
the same $a^4$ per pair, contract each pair by the
color metric divided by three and take **one signed
expectation of the product**. Let $V_j^{(q)}$ be the sum
of the absolute values of these scalar entries with
weight $\prod_i\chi_i(au_i)$ in the fixed box, with
equal physical roots within each pair and fine separation
greater than $d_0$. Uniformly in mass,
$$
 \boxed{\displaystyle
 \liminf_{j\to\infty}\inf_{|m|\le1/2592}
       \frac{V_j^{(q)}}{(\log\beta)^q}
          \ \ge\ \frac{\prod_{i=1}^q
                       (c_i\int\chi_i(x)\,d^4x)}{(1280000 q)^q}.}    \tag{4}
$$
For the proof take $B$ as in §2 with
$0<\alpha<1/(1280000 q)$. Restrict the two arguments of
each pair to a common $B$-cell and multiply by the sign
of its free lattice kernel at the given displacement,
zero on zeros. This is a test of modulus at most one.
The prefixes cancel in the product before gauge integration,
even when two different pairs share any part of a prefix.

Apply [growing hierarchy §3](wilson_growing_hierarchy_dec22.md)
at fixed offsets to this **specified product of scalar
pairs**. No extra matching is taken. Here the sign is
a constant at fixed offsets and each spatial weight is
the original translated $\chi_i$ with $a^3$. The distinct
time supports guarantee disjoint padded intervals and
the time sums with factor $a$ are bounded. Consequently
the error after summing every offset is at most
$$
 C B^{10q}\left(R^{-3/16}(1+\log R)^{1/4}
                  + B^3(1+\log R)/\lfloor\sqrt R\rfloor\right)=o(1).
$$
In particular this application does not apply a smooth-test
bound to the sign function. Each remaining scalar quadrature
is the free sum of §§1–2 for its pair. The tested reading is
therefore $\prod_i(c_i\log B\int\chi_i+O(1))+o(1)$.
Its modulus bounds the absolute sum from below in the
sense $V_j^{(q)}\ge|\text{tested reading}|$. Divide and
take $\alpha$ up to its endpoint to obtain (4).

This lower bound already occurs with both odd tag lists
empty. All pairs can avoid every fixed number of fine
layers about coincidence. In the commuting exponential
the full absolute coefficient sum at this degree includes
at least the corresponding ordered lower bound divided
by $(2q)!$, by symmetry and the color contraction estimate
of variation §4. These lower bounds concern absolute
coefficients. The signed sum on fixed smooth tests can
have a finite limit, as exhibited on the smaller sides
in growing hierarchy (1)–(3).

Signed by OpenAI Codex GPT-6 /root under Li Botao.
