# Retaining the shorter distances in a rejected cube

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C14.1 at C18 and D01. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [the local velocity (5)](overlap_thermal_density_velocity_dec24.md)
and [the field-selected trace (1)–(3)](overlap_thermal_density_masks_dec24.md)
at **4650b737ffbe3c4c68b9502ac9d4a624aeaa73eb**.
Keep their thermal grid, $0\le m\le1$ and $\beta/\log N$
in a compact positive interval. For the local passing test
use $q=\ell^{10}/\sqrt\beta$, $\ell=1+\log\beta$.
The smaller parameter in the field-selected trace remains
$\ell^2/\sqrt\beta$.

## 1. Exact subdivision of the weights

Let $H_+$ and $H_-$ be the largest powers of three at most
$\beta^{2/5}$ and $\beta^{6/25}$, respectively. Take each
power of three between them. At level $H$ use the height
$t_H=\ell^2/H$, the grid step $D=H/27$, grid centers $z$
with coordinates multiples of $D$ modulo $N$, and the
$H$-site cube $Q$ centered at $z$. All these steps are
integers dividing $N$ for large $\beta$. For $y$ a site set
$$
 \phi_Q(y)=\prod_{\mu\ {\rm axes}}
        (1-|y_\mu-z_\mu|/D)_+ ,
$$
using centered distances. Each is a nonnegative central
weight of maximum one and Lipschitz constant at most $C/H$.
At each level the weights sum to one. For $H>H_-$,
$$
             \phi_Q(y)=\sum_{Q'\ {\rm at}\ H/3}
                                      \phi_Q(z')\phi_{Q'}(y).       \tag{1}
$$
Indeed each one-dimensional function is linear between
consecutive fine nodes, with all breakpoints among those
nodes. Take the product of the interpolation identities.
A positive coefficient requires $|z'-z|_\infty<D$, so
$Q'\subset Q$. At any one level the number of cubes
containing a fixed site is at most $C$.

With the maximum over nondegenerate internal rectangles
of longer side $L_I$ put
$$
 h_Q=\max_I\frac{|1-U_I|}{q\sqrt{L_I}},\qquad
 \theta_Q=\min(1,(2-h_Q)_+),\qquad J_Q=\mathbf1_{\{h_Q\ge1\}} .
$$
Use incoming weights $w_Q=1$ at the top and recursively
$$
 w_{Q'}=\sum_{Q\ {\rm at}\ H}
            \phi_Q(z')w_Q(1-\theta_Q),\qquad
                         \lambda_Q=w_Q\theta_Q .                    \tag{2}
$$
These numbers are between zero and one by the partition
at $z'$. Write $J_H(y)=\sum_{Q\ {\rm at}\ H}
                   w_Q(1-\theta_Q)\phi_Q(y)$.
Then $0\le J_H\le1$, $|J_H|\le H^4\sum_{Q\ {\rm at}\ H}J_Q$.
The incoming site weight one decomposes exactly into
$\sum_Q\lambda_Q\phi_Q+J_{H_-}$, summing over all levels.
In particular for $H<H_+$,
$$
 \sum_{Q\ {\rm at}\ H}w_Q
               \le C\sum_{Q\ {\rm at}\ 3H} J_Q                      \tag{3}
$$
by the bounded number of child centers in the support of
one parent. No probabilistic independence enters (1)–(3).

For brevity in this proof write $\widehat W=\widehat W_1(t_{H_+})$
for the full free-subtracted height combination. Then
$$
 \begin{aligned}
 \widehat W
   &=\sum_{Q\ {\rm all\ levels}}\lambda_Q\widehat W_{\phi_Q}(t_H)
        +\widehat W_{J_{H_-}}(t_{H_-})\\
   &\quad+\sum_{\substack{H_-<H\le H_+\\{\rm ternary\ levels}}}
       \big(\widehat W_{J_H}(t_H)-\widehat W_{J_H}(3t_H)\big).
 \end{aligned}                                                       \tag{4}
$$
At each step add and subtract the reading of the rejected
part at the next height and use (1). This is fieldwise
linearity in the weight. No diagonal spectral reading has
been conditioned on any choice of frames.

## 2. Probability of the rejected parts

For any probability $\nu$ with density relative to
$\mathbb P_{\rm g}$ write $\mathcal H$ for its relative
entropy. Let $E_Q$ be the sum of the fundamental deficits
on the internal faces of $Q$. Uniformly in the level, for
every fixed $L>0$,
$$
 \begin{aligned}
 \mathbb E_\nu\sum_{Q\ {\rm at}\ H}J_Q
       &\le C\ell^{-20}\mathcal H+C_L V\beta^{-L},\\
 \mathbb E_\nu\sum_{Q\ {\rm at}\ H}J_Q E_Q
       &\le C\beta^{-1}(H^4\ell^{-20}+1)\mathcal H
                                           +C_L V\beta^{-L}.       \tag{5}
 \end{aligned}
$$
To prove the first bound split centers by residues modulo
$9H$ in each axis. There are at most $243^4$ classes.
For one class use cells of $9H$ bonds centered on the
listed centers with a common rounding of the walls. Their
grid divides $N/2$ for large $\beta$. Each rectangle in
the $H$-site cube has its closed short-side neighborhood
strictly internal. Use [perimeter (1)](overlap_path_perimeter_dec20.md)
for one prescribed rectangle in each of $j$ distinct cells.
On simultaneous failure with those witnesses the Markov
bound is $\exp(Cj-c\ell^{20}j)$. The number of witness
lists is at most $(C H^8)^j$. Thus the probability for
any such $j$ failures is at most $\exp(-c'\ell^{20}j)$.
Expanding the product with one factor
$1+(\exp(c_1\ell^{20})-1)J_Q$ per cube gives a log moment
at most $C V e^{-c_2\ell^{20}}$ for $0<c_1<c'$.
Apply [entropy (5)](overlap_pressure_variation_dec19.md)
and sum the bounded number of classes.

For the second bound the internal face sets in one class
are disjoint. Use the pure joint face estimate and positive
part expansion of pressure variation §4 for
$(\beta E_Q-A_0 H^4)_+$ with large fixed $A_0$.
The log moment at a fixed small positive coefficient is
at most $CV e^{-cH^4}$. The face estimate there applies to
these polynomial widths: use its auxiliary grid $9H$ and
only unit faces, or partition the unit faces as in that
proof with its original auxiliary grid. Apply entropy and
$\beta J_Q E_Q\le A_0 H^4 J_Q+(\beta E_Q-A_0 H^4)_+$.
This gives (5).

Suppose for now that
$\nu(\mathcal E^c)\le e^{-Vs}$ for the event in the
field-selected trace, $s=\ell^{33}\beta^{-3/2}$. Then
$$
 \mathbb E_\nu\left|\widehat W-
        \sum_{Q\ {\rm all\ levels}}\lambda_Q\widehat W_{\phi_Q}(t_H)\right|
           \le C V\ell^C\beta^{-2}+o(1)\mathcal H .                 \tag{6}
$$
Indeed (3) of that trace bounds each difference on
$\mathcal E$ in (4) by
$$
 C\ell^9\left(\sum_{Q\ {\rm at}\ H}J_Q+V\beta^{-2}\right).
$$
Off $\mathcal E$ use $C V\ell$ by the operator norm and
the smallest height. The sum over at most $C\ell$ levels
has entropy coefficient at most $C\ell^{-10}$ by (5).
For the last reading at $H_-$ use
[local quadratic (1)](overlap_local_quadratic_dec19.md)
on each cube at both heights. The expectation costs at most
$$
 C\ell^2\beta^{-1}(H_-^4\ell^{-20}+1)\mathcal H+C_L V\beta^{-L}
$$
by (5) and $1-\theta_Q\le J_Q$. Since $H_-^4/\beta\le
\beta^{-1/25}$ this proves (6). The term depending on the
whole volume in the field-selected estimate has been paid
once per level, including when there are many rejected cubes.

## 3. Differentiating the selection

On positive gauge weight set
$$
 \mathcal V=\sum_{Q\ {\rm all\ levels}}
                 \lambda_Q\widehat{\mathcal V}_{\phi_Q}(t_H).
$$
Each term is set to zero outside $h_Q<2$. The formula for
the local velocity holds on $h_Q<3$, including a neighborhood
of the transition. The extension is Lipschitz at each finite
cutoff. At any link the total maximum norm is at most
$C\ell^C q$ by the bounded overlap and the number of levels.
The divergence term from differentiating the weights obeys
$$
 \frac1\beta\mathbb E_\nu
   \sum_{Q\ {\rm all\ levels}}
               |\widehat{\mathcal V}_{\phi_Q}(t_H)\lambda_Q|
                          \le o(1)\mathcal H+C_L V\beta^{-L}.        \tag{7}
$$
Here use zero when $\theta_Q=0$ almost everywhere. Along
any velocity of maximum norm $v$ the weak derivative of
$\theta_Q$ has magnitude at most
$4 v\sqrt H J_Q/q$, since a rectangle has at most $4L_I$
bonds. This also bounds directional derivatives of the
maximum at differentiability points by the worst active
derivative. To bound the derivative of $\lambda_Q$ expand
(2) backwards. The deterministic interpolation coefficients
are nonnegative and sum to one at each node. Thus for any
one descendant velocity the total cost at a given ancestral
level is at most $C\ell^C\sqrt{H_+}$ times the sum of $J_P$
over possible ancestors $P$ at that level, including $Q$
itself at its own level. All remaining factors of (2)
are bounded by one. Each $P$ contains every possible
descendant, at most $C\ell(H_+/H_-)^4$ of them in total.
The deterministic factor before (5) is therefore at most
$$
 C\ell^C\beta^{-1}\sqrt{H_+}(H_+/H_-)^4
        \le C'\ell^C\beta^{-1+1/5+16/25}
        = C'\ell^C\beta^{-4/25}.
$$
This proves (7) even after summing all levels. The weights
are Lipschitz, so a weak product rule suffices.

## 4. Original action and free center

For the probabilities considered in (6), uniformly when
that exceptional bound holds,
$$
 \boxed{\begin{aligned}
 \mathbb E_\nu|\widehat W-\mathcal V E_{\rm tot}|
      &\le C V\ell^C\beta^{-9/5}+o(1)\mathcal H,\\
 \frac1\beta\mathbb E_\nu\left|
             \operatorname{div}\mathcal V - V a(m)\right|
      &\le C V\ell^C\beta^{-9/5}+o(1)\mathcal H,\\
 \frac1\beta\left|\mathcal V\log\prod_{f\ {\rm faces}}w(U_f)\right|
      &\le C V\ell^C\beta^{-2}.
 \end{aligned}}                                                       \tag{8}
$$
For the first line combine (6) and local velocity (5).
At every level the sum of the cube volumes is at most
$C V$. The remaining localization error at the top costs
$C V\ell^C/(\beta H_+^2)\le C' V\ell^C\beta^{-9/5}$.
At smaller levels (3) and (5) bound its expectation by
$$
 C\ell^C H_+^2\mathcal H/\beta+C_L V\beta^{-L}
                           =o(1)\mathcal H+C_L V\beta^{-L}.
$$
For the second line use (7) and local velocity (5).
By [the thermal grid comparison §6](overlap_pressure_variation_dec19.md),
$|\widehat a_N(m,t_H)-a(m)|\le C(t_H^2+N^{-1/20})$.
After division by $\beta$ the same calculation as for the
localization error bounds this cost since $S_{\phi_Q}\le H^4$.
The exact site partition in §1 leaves only the missing
weight $J_{H_-}$ multiplied by $a(m)/\beta$. Its expectation
costs at most $C H_-^4 \ell^{-20}\mathcal H/\beta+C_L V\beta^{-L}$
by boundedness of $a(m)$ and (5). This proves the second
line. The last one follows by summing the collar bound in
local velocity (5). No comparison between the tilted and pure
probabilities has yet been assumed except the specified
exceptional probability in (6).

Signed by OpenAI Codex GPT-6 /root under Li Botao.
