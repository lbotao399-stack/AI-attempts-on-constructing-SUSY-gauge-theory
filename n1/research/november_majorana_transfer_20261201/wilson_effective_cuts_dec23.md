# Electric-label tails on finitely released cuts of an arbitrarily long Wilson cylinder

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270).
Wilson–Majorana C14 and C18. Li Botao, operator.
OpenAI Codex GPT-6 /root, 23 December 2026 UTC.
Use the [mass, lengths and canonical action](wilson_effective_target_dec23.md)
at **e96d1c8b11a05e5b1327f13f9b9c19021a0f9792**.
Constants $C,c>0$ in this proof are independent of all those
parameters. The volume costs below concern transverse dimensions
and the number of links actually used.

## 1. Cost of omitting a finite set of Gauss projections

In physical time write $K$ for the original kinetic convolution,
$V=K^{1/2}$, $v$ for the magnetic weight, $B=vF_m^{\rm can}$,
and $W=v^{1/2}L$ with $L$ from [balanced rows (1)](wilson_joint_odd_blocks_dec14.md),
blob **cc6dac600abbedcea6c5fbd9a239033720b0cbf2**. Thus
$WW^\dagger=B$ and the kinetic-centered transfer is $VBV$.
Let $\mathcal H(S)$ impose Gauss invariance only outside a set
$S$ of spatial sites. We claim
$$
 \boxed{\displaystyle
 \operatorname{Tr}_{\mathcal H(S)}(VBV)^N
        \le Z_2\,\exp[C |S|\log(2+\beta)],
       \qquad  Z_2\le e^{C N^3}Z_1.}                               \tag{1}
$$
The last comparison is [signed pressure §4](wilson_signed_pressure_dec12.md)
on the $N^3$ changed bonds. There is no dependence on $L_1$.

For doubled spins $l=(l_x)$ on the slice let
$d_l=\prod_x(l_x+1)$, the dimension of the site representation,
and $Z_l$ its multiplicity trace. By
[the character decomposition (1)](wilson_twist_charge_dec20.md),
blob **7f67e46213700783678da65ec127a03f13f27b59**, the left
side of (1) sums $d_l Z_l$ over lists supported in $S$.
By [passage (2)](wilson_cylinder_passage_dec22.md),
blob **ee0d8c331657ff1e458964cc3f30173f2fad8ed3**,
$0\le Z_l\le d_l Z_2$ for **every** list.
Indeed in the $x$ trace the time characters are slice
multiplications of norm at most their dimensions. Trace
Hölder uses parity of norm one and the same $L_1$ powers.
The constant in this estimate is independent of $l$.

For $q_j=1+j/(216\beta)$ put
$$
 \Phi(k)=\sum_{\substack{\lceil216\beta\rceil\le j\le k\\
                              {\rm doubled\ spins}}}\log q_j ,
 \qquad \Phi(l)=\sum_{x\ {\rm sites}}\Phi(l_x).
$$
For any maximizing site $x$ of height $k\ge\lceil216\beta\rceil$,
[static sectors (6)](wilson_static_sectors_dec20.md),
blob **3529e4c5c0f9a556957bc9fdd39e1848706df8a7**,
with a fundamental and physical period $N$, gives
$$
               q_k^N Z_l\le 2\max_{l'} Z_{l'} .
$$
This uses six incident links, a Fock spin at most two and
the two fundamental coupling outputs on each link. These
are unchanged on this rectangle. An output lowers $k$ by
one and changes one neighbor by one in either sense. Thus
$d_{l'}/d_l\le4$ and $\Phi(l)-\Phi(l')\le 2\log q_k$.
The output need not be supported in $S$.

For $Z_l>0$ take the maximizing output. The quantity
$e^{N\Phi(l)/4} Z_l/d_l$ is multiplied by at least
$q_k^{N/2}/8\ge2$. This process must terminate, since
the total spin never increases and there are finitely
many lists below a fixed total at fixed volume. Hence
$$
                 Z_l\le d_l Z_2 e^{-N\Phi(l)/4}.
$$
Use the estimate on the terminal list, where the potential
is zero, and descend through the inequalities. The label
sum on one released site is bounded by
$$
 \sum_{k\ge0\ {\rm doubled\ spins}} (k+1)^2 e^{-N\Phi(k)/4}
     \le C(1+\beta)^3 ,
$$
by geometric summation above the threshold. This proves
(1) without a factor for selecting a defect anywhere on the
whole cylinder.

## 2. Electric labels on the bonds of a local insertion

For a finite list $R$ of static representations write $d_R$
for the dimension of its tensor product and $\mathcal H_R$
for singlets with these slots. A slot at a site changes
the Gauss constraint there. Let $I$ be a finite set of
spatial bonds. Put the sites of $R$ and both ends of every
bond in $I$ into $S$. Let $P_j$ project onto **total**
doubled label at most $j$ on $I$, with every other bond
free. For $p=2N$, $G_R=W^\dagger V$ restricted to
$\mathcal H_R$, we have
$$
 \boxed{\begin{aligned}
 \|G_R\|_p &\le d_R^{1/p} Z_2^{1/p},\\
 \|G_R(1-P_j)\|_p
  &\le d_R^{1/p} Z_1^{1/p}
      \exp[C(N^2+|S|\log(2+\beta)+\beta|I|)-j].
 \end{aligned}}                                                      \tag{2}
$$
Here the Schatten $p$ norm is the $p$th root of the sum
of the $p$th powers of singular values. The first line uses
the character calculation with the unreduced tensor.
For the second use the larger Hilbert space
$\mathcal H(S)$ tensored with the slots. Restricting the input
only decreases singular values. The factor from the slots in
this norm is $d_R^{1/p}$. All label projections commute with
the site action. On the larger space the gauge variables
in $I$ have unrestricted product Haar measure.

Freeze those links to identity in $B$ only, calling the result
$B_0$. In quadratic form order on the larger space
$$
             e^{-C\beta |I|} B_0\le B\le e^{C\beta |I|}B_0 .          \tag{3}
$$
The omitted site constraints include both ends of each link,
so freezing is compatible with the remaining symmetries.
There are at most four changed spatial plaquettes per bond.
For the Fock part move the links on shortest group arcs of
bounded length, one at a time. The derivative of the coherent
exponent in the original variables is a sum of boundedly many
two-fermion entries of bounded coefficient at the two ends.
After the left and right inverse frames of balanced rows (1)
each row has operator norm at most $C$ since
$B_m\ge(1+m)1$. The same formula for the joint two-row insertion
keeps any contraction. Thus the derivative of $F_m^{\rm can}$
is bounded above and below by $C F_m^{\rm can}$ and its
negative. Integrate this form inequality to obtain (3).

By (3), compression to $1-P_j$, and positive eigenvalue
min–max, the $p$th power of the desired norm without the
static factor is at most
$$
 e^{C N\beta |I|}\operatorname{Tr}_{\mathcal H(S)}(VBV)^N
 \frac{\operatorname{Tr}[(1-P_j)K_I^N]}
      {\operatorname{Tr}K_I^N}.                                    \tag{4}
$$
Indeed $VB_0V$ factors into $K_I$ and a positive operator
on the remaining variables. Apply the upper comparison
before factoring and the reverse comparison afterwards to
the full trace. No order of noncommuting integer powers is
assumed.

Use the [convolution eigenvalues (1)](../wilson_signed_electric_flux/README.md),
blob **a05dd65782d515e86dafe15a0d18e70575f8b251**,
$\lambda_l=2e^{-\beta} I_{l+1}(\beta)/\beta$ of multiplicity
$(l+1)^2$ per link, where $I_n$ is the modified Bessel
function. From the positive Laurent coefficients in
$\exp[\beta(z+1/z)/2]$ at $z=e^4$,
$\lambda_l\le e^{C\beta-4l}$, and
$\lambda_0\ge e^{-2\beta}$ by the constant test.
The ratio in (4) is at most
$$
 e^{C N\beta |I|-2Nj}
       \left(\sum_{l\ge0\ {\rm doubled\ spins}}(l+1)^2e^{-2Nl}\right)^{|I|}.
$$
Apply (1) and take the $2N$th root. This proves (2) also
for the adjoint half step with the projection on its output.

For later use, on total label at most $J$ the inverse of
$K_I^{1/2}$ has norm at most
$$
                  e^{C\beta |I|+C J\log(2+J)} .                     \tag{5}
$$
In fact the initial Bessel term gives
$\lambda_l\ge e^{-\beta}(\beta/2)^l/(l+1)!$.
Bound $(l+1)!$ by $(J+1)^l$ and use $\beta\ge4$.
This is a bound only after the projection.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
