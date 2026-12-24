# Removing the comparison rows in the original integral

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C14.2, C15 and C18. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [the body (1)–(2)](overlap_growing_pins_target_dec24.md),
[the threshold (1)](overlap_growing_pins_lift_dec24.md)
and [the translation (3)–(6)](overlap_growing_pins_translation_dec24.md)
through **07093d076630644c6ea5592867890827ae5bae66**.

## 1. Simultaneous estimates

For every fixed nonnegative pair diagonal $P$, every set $M$
of sites and every set $F$ of distinct positive faces, write
$$
 I(M,F)=\int p_M
   \prod_{f\in F\ \mathrm{faces}}
        \big(\mathbf1_{\{E_f\ge\tau\}}\exp(c/s_f)\big)
                                                  \,d\mu_\beta.
$$
Integrals use just positive gauge support with the original
zero extension. There are absolute $c>0$, $A\ge1$ such that
uniformly on the stated range including $m=0$,
$$
 \boxed{\displaystyle I(M,F)\le
       Z_\varnothing A^{|M|}e^{-\beta^{3/4}|F|}.}                    \tag{1}
$$
In particular $P=0$ and $M=\varnothing$ use precisely the
original retained body in both numerator and denominator.
The factor $c_b^{6V_b}$ cancels. If just a subset of charge
pairs at the indicated sites is added, the same upper bound
holds by positivity of the pair coefficients. The bound
for inserting further sites in the presence of any already
fixed such masses follows by including these masses in $P$.

Fix $A=4(1+C_2^2)^6$ from translation (6). Use the lower
bound $c_4/s_f-C$ on $\log(w(1)/w(U_f))$ from the
[angular integral (1)](overlap_collar_rotations_dec20.md),
blob **ba8a4f4d97f1eb172060d15c3628e468d742a527**, and choose
$0<c<c_4$. At fixed finite volume the number
$$
 \rho=\max_{M,F}
    \frac{I(M,F)e^{\beta^{3/4}|F|}}{Z_\varnothing A^{|M|}}
$$
is finite by this bound and compactness. It is at least one.

## 2. A rough face at the maximum

Suppose $F\ne\varnothing$ and choose a specified face in $F$.
On its rough event use
[the mask lists (2)](overlap_hard_correlations_masks_dec24.md)
and [geometric replacement (1)–(5)](overlap_energy_replacement_dec23.md),
blob **98ad9a0f08de3e0c256da9f6afe217a38c514740**.
For link masks $\mathcal M$ of size $k\ge1$ incident to the
chosen face put $I(\mathcal M)$ for their incident faces and
$E_{\mathcal M}$ for the sum of these deficits. For
$J_R=\lceil(1+\log R)^5\rceil$ the number of such listed masks
is at most $\exp[Ck(2J_R+1)^4 R^4]$. At least one has
$$
 E_{\mathcal M}(U)\ge c_0 k R^{-4-\eta_0/2}.
$$
For this mask the halved outgoing configuration has a product
of Haar balls on its $k$ links with negative log volume at most
$Ck(1+\log R)$, fixing all other links. On those balls
$$
 E_{\mathcal M}(Z)\le5 E_{\mathcal M}(U)/8,\qquad
 E_f(Z)\le s_*/2 \quad(f\in I(\mathcal M)).
$$
This uses the geometric part of mask §§1–2 before any
fermion comparison. The balls have radius $c_1 R^{-4-\eta_0/2}$
with $c_1$ sufficiently small.

Write $S_{\mathcal M}$ for $\beta E_{\mathcal M}$ plus
the sum of $\log(w(1)/w(U_f))$ on the incident faces.
The constants removed from the original density are identical
on both sides. For $G_F=F\cap I(\mathcal M)$, translation (4)
with the indicators dropped, the collar bound and integration
on the balls give
$$
 \begin{aligned}
 p_M(U)e^{-S_{\mathcal M}(U)}
       \prod_{f\in G_F\ \mathrm{faces}}e^{c/s_f}
 &\le e^{-3\beta E_{\mathcal M}(U)/8+C k(1+\log R)}
       \sum_{Y\ \mathrm{site\ sets}} h_{\mathcal M}(Y)
       \int p_{M\cup Y}(Z)e^{-S_{\mathcal M}(Z)}
                                      \,dZ_{\mathcal M}.
 \end{aligned}                                                       \tag{2}
$$
The last integral is enlarged to all product Haar on the
mask. Every coefficient is independent of the exterior and
of the incoming configuration. Replace $E_{\mathcal M}(U)$
on the right by its lower bound, sum the resulting nonnegative
right sides over all listed masks and remove the incoming
indicators on $G_F$ in estimating each contribution. Only
existence of one successful mask was used in (2).
Integrating over the incoming mask costs at most one.
All remaining tests are exterior. The outgoing integral
restores $I(M\cup Y,F\setminus I(\mathcal M))$ exactly.

There are at most $6k$ incident faces. Thus after dividing by
$Z_\varnothing A^{|M|}e^{-\beta^{3/4}|F|}$ the bound is
$$
 \rho\sum_{\substack{k\ge1\\\mathrm{mask\ sizes}}}
 \exp\!\left\{k\left[
 C(2J_R+1)^4 R^4+C(1+\log R)+C_4 A^2 b^{23}
       +6\beta^{3/4}-\tfrac38 c_0\beta R^{-4-\eta_0/2}
                  \right]\right\}<\rho/2 .                          \tag{3}
$$
Indeed $1-(4+\eta_0/2)/20>3/4$,
$23\kappa/4<3/4$ and $R<2\beta^{1/20}$.
The factor $A^{|M\cup Y|-|M|}\le A^{|Y|}$ was already
included in translation (4). No inverse of an unaugmented
field at either endpoint entered (2).

## 3. A pin at the maximum

If $F=\varnothing$, $M\ne\varnothing$, take $z\in M$,
$M_0=M\setminus\{z\}$. Apply translation (6) at $M_0$.
The empty image term contributes at most
$\rho(1+C_2^2)^6/A=\rho/4$ to the normalized bound.
For each nonempty $Y$ take its first site in a fixed ordering.
It must lie in $B$ and hence has one of at most $C b^4$
specified witnesses. Drop all other indicators. Each such
term is bounded by $I(M_0\cup Y,\{f\})$ for the witness $f$
since $e^{c/s_f}\ge1$. The remaining normalized cost is at most
$$
 \frac{\rho}{A}\,C b^4 e^{-\beta^{3/4}}
       [1+(C_2+C_3 A b^{10})^2]^6 <\rho/4 .                          \tag{4}
$$
Here $Y$ may meet $M$ or even contain $z$. Both estimates
use the same finite maximum. Only $M=F=\varnothing$ can
attain it, proving (1).

## 4. Stronger fixed thresholds and multiple marked slots

For any fixed $0<\tau_0<s_*$, replace $\tau$ by $\tau_0$
**in the face tests** of (1) and $\beta^{3/4}$ by
$c_{\tau_0}\beta$ with sufficiently small $c_{\tau_0}>0$.
Keep the original moving $B$ in the translation. To see this,
use the fixed-threshold list and energy lower bound of
geometric replacement (1), with fixed ball radius.
Use (1) already proved for the empty face set. For nonempty
sets use (2) and induction on the number of remaining tests.
In (3) the first two costs become constants, the negative
term becomes $-c'\beta$ for some $c'>0$ and
$6c_{\tau_0}<c'/2$ suffices. This proves the assertion.

For $q$ distinct specified fine charge pairs with site set $Y$,
the probability cost of requiring all those sites in $B$ is
bounded as follows, with any additional fixed site set $M$:
$$
 \frac1{Z_\varnothing}\int \mathbf1_{\{Y\subset B\}}p_M\,d\mu_\beta
       \le A^{|M|}\exp[-c_6\beta^{3/4}q/b^4].                       \tag{5}
$$
Greedily retain a maximal list of pairs with disjoint
radius-$(4b+4)$ witness neighborhoods, including incident
faces. A retained pair excludes at most $C b^4$ pairs by
site counting including six charge pairs per site. For each
retained pair sum over at most $C b^4$ witnesses and apply
(1) to the distinct faces. The price per retained pair is at
most $C b^4 e^{-\beta^{3/4}}\le e^{-\beta^{3/4}/2}$.
This also proves (5) when the inserted mass increments are
on just the indicated pairs in $M$.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
