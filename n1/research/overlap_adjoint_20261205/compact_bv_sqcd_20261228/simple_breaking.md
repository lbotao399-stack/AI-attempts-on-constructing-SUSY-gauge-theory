# Normalized Ward equation and the nonzero simple-group current

This treats the *combined* current, its breaking and each of the other charge channels on the same increasing-order history. A fixed-trajectory lower test in a charged channel is replaced by a test using that history itself. The local subtractions retain a congruence involving the dual Coxeter number.

## 1. Statement

Use all hypotheses, choices and conditional inputs of [Current](simple_current.md), [Positive products](simple_positive.md), [Microscopic words](simple_letters.md) and [Short distances](simple_short_distance.md), with the marked recursions of [Columns](simple_columns.md). We also use the proofs of [Breaking sections 1–4](../overlap_schedule_breaking_dec26.md) and the [deletion calculation](../overlap_physical_current_deletions_dec26.md) at the revision of Start. In particular take $G$ compact simply connected simple, one real adjoint block, $m=2h^\vee$, and the sequences chosen there. Write $M=M_{0,N}$, $R_s=M_{s,N}$ and $D_{\rm box}$ for the physical period. Superscripts on the Ward rows are charges modulo $m$.

**Conditional result.** There is a nonzero, unit-normalized linear combination $J^u$ of the two renormalized currents $S,T$ of Current (1) such that in four-space
$$
       \sum_\mu \omega_\infty\big(J^u_\mu(\partial_\mu f)W\big)=0       \tag{1}
$$
for all physical spectator products $W$ with their prescribed internal coincidences, separated from $\operatorname{supp}f$. This includes the fixed auxiliary observations with the buffer and support conditions of Microscopic words (11). Reflection gives the opposite spin. The conserved combination in this space is **unique up to phase**, even testing only against the weight-$7/2$ fields. In the normalization at a small scale $q$, the coefficient of $T$ relative to the vector norm is at most $P_q^C\epsilon_q$ as in (8) below. Unit normalization here refers to coordinates at a fixed physical reference. The normalization by the charge algebra is a further question.

At finite cutoff each charge of the normalized breaking has an $O_{D_{\rm box},W}(a_N^{1/20})$ expectation error **after** the local subtractions of section 4. Their weight budgets and power bounds are given there. This includes a distinct $-3$ channel if $m>4$. The identity (1) with separated fields does not imply that an individual unsubtracted contact has a limit.

## 2. The normalized rows

For the plus output take the two equations $\mathcal E_1,\mathcal E_2$ and the five charge $-1$ coordinates of Current. Use its $q_N$ and let $w_N=w(\mathcal E_1^{(-1)}-q_N\mathcal E_2^{(-1)})=(v,x)$ from Current (7), so $x_3=0$. Put $\hat u=(x_1,x_2)-v$. No factor $k_1$ is used here. Then $q_N\to1$ and $\hat u\to(1,0)$ uniformly in period. Denote by $\mathcal D_N[w_N]$ the raw profile and equation stencils in those units. For the two current columns of weight $7/2$ let $B_N$ take their **raw** coordinates into the fixed reference coordinates of the fields. With the same stencils and level-zero reference, $B_N=a_0^{-4}\mathcal L_{N,0}^{-1}$ restricted to these two copies, with the identical spin intertwiner suppressed. This follows from the singleton definition in Columns section 5. Use a single charge and output convention on all the stencils. Signed permutations give a common matrix on the two copies for the output spin components. The same reasoning in the unique charge $+1$ spinor block gives a scalar $B_N^+$.

For each $\eta>0$ all singular values of these two maps lie between $c_\eta M^{1/2-\eta}$ and $C_\eta M^{1/2+\eta}$. Indeed the leading one-step weight after summing children is $L_{s+1}^{4-7/2}$ times $(t_s/t_{s+1})(h_s/h_{s+1})$, with the $C_j/L_{s+1}$ relative errors of Columns. There is no lower coordinate in odd parity and the profile is constant in the reading. The factors and their inverses are uniformly bounded after extracting the power, so the growing ratios absorb any fixed constants on the sufficiently late levels. Fixed changes of physical units and reference contribute bounded factors only.

Define
$$
      \Lambda_N=\|B_N\hat u\|,\qquad c_N=a_N\Lambda_N,\qquad
      u_N=B_N\hat u/\Lambda_N .
$$
Then $c_\eta M^{-1/2-\eta}\le c_N\le C_\eta M^{-1/2+\eta}$. In finite-cutoff physical coordinates the current $-\mathcal D_N[w_N](f)/c_N$ equals $J^{u_N}_{N,\mu}(\partial_\mu f)$ summed over $\mu$, up to normalized currents on an error profile of size $O_\eta(a_N^{2-\eta})$ in every fixed smooth norm. This follows by centered summation by parts: the order-three error on $f$ costs $a_N^3\|B_N\|/c_N$. We use the exact stencil on the left at coincidences.

Write
$$
 \begin{aligned}
       G^{(-1)}&=c_N^{-1}\big((\mathcal E_1-q_N\mathcal E_2)^{(-1)}
                                                 -\mathcal D_N[w_N]\big),\\
       G^{(r)}&=c_N^{-1}(\mathcal E_1-q_N\mathcal E_2)^{(r)}
                                      \qquad (r=+1,-3,\ r\ne-1)
 \end{aligned}                                                       \tag{2}
$$
with duplicates taken once. One can replace $q_N$ by any bounded coefficient in the second line, or take either individual equation there. With the many-label profile units of Columns the bound needed on each row at $s$ is
$$
            |G_s^{(r)}|\le C_{\eta,D_{\rm box}}M_{0,s}^{1/2+\eta}
                                      R_s^{-1/20}.                  \tag{3}
$$
For $r=-1$ and for a distinct $-3$, Current (5) gives the stronger $C_\delta M^{1/2+\delta}R_s^{-3/2+\delta}$ before redistributing small exponents. The norm for a profile bounded with derivatives in the larger $\rho_s$ units is no greater than for the $a_s$ units used there. Equation (3) follows by choosing $\delta$ sufficiently small. For $m=4$ the $-3$ terms are already included in $+1$.

## 3. A lower test on the same history

Consider an unnormalized charge $+1$ equation row $A$. Its sole reading through weight $9/2$ is the constant-profile coordinate of
$$
          R^+(f)=\sum_o f(a_N o)
                      (h_N t_N)^{-1}\gamma(F(o))\cdot X_+(o).
$$
By the last part of Current section 3 there is one number $y$ (depending on the row, depth and period) and
$$
       A=yR^++A',\qquad |A'_s|\le C_\delta R_s^{-3/2+\delta},
       \qquad |R^+_s|\le C_\delta R_s^{1/2+\delta}.                  \tag{4}
$$
Use a fixed separated test $W_N$ in the reflected weight-$7/2$ reference coordinates. By Short distances section 4 there exist fixed profiles and a component with
$$
                   |\omega_N(R^+(f)W_N)|\ge c\,|B_N^+|
                                           \ge c_\eta M^{1/2-\eta}  \tag{5}
$$
on all sufficiently large selected periods and then depths. This uses the unique copy of the spinor in this channel. In particular the map from the raw to the renormalized insertion is exactly scalar at this lowest weight. The test for (5) can be chosen first in the four-space limit. Its value is a nonzero number, and convergence at each stage then bounds it below. There is no use of a bound in a limit with a different gauge coefficient.

For completeness the separated product with $A'$ is $O_{D_{\rm box},\eta}(M^{-3/2+\eta})$. For an array with the $A'$ occurrence alone take out $M^{-3/2+\delta}$ in (4), leaving at most $C M_{0,s}^{3/2}$. A joint birth involving $W_N$ costs at most a fixed power of $M_{0,s}$ by Columns and has the extra $e^{-c_\delta M_{0,s}^{19/20}}$ cover gain above a fixed level by the separation. Below the birth level the worst linear growth for the joint piece summed over children is $C_j L_{s+1}$ per step by the weight-three estimate, hence at most a further fixed power of the birth scale. The scalar sum and the low-scale residual with one changed occurrence are summable with these gains and bounded at the fixed period by Vacuum. There is no mixed subtraction since the supports are disjoint. This proves the asserted estimate. By Microscopic words (11) the corresponding expectation with $A$ is exponentially small. Thus (4)–(5) give
$$
           |y|\le C_{\eta,D_{\rm box}}M^{-2+\eta}.                  \tag{6}
$$
Consequently $c_N^{-1}(|y||R^+_s|+|A'_s|)$ satisfies (3). This also bounds the coefficient of the full allowed charged equation separately from the $-1$ divergence fit. This argument gives a quantitative use of the short-distance theorem at a **fixed** physical scale while the cutoff is removed.

## 4. Products and contacts

Let $O_i$ be physical labels of arbitrary fixed weights $\Delta_i$, $\Phi$ a smooth joint test and $W$ a spectator as above, separated from the group of these labels and $f$. Use $T_N$ for the products of Columns and the final scalar prescription of Positive products. For $G$ one of (2) and each nonempty subset $J$ of the physical labels there is a local insertion $C_N(G;O_J)$, supported on the joint diagonal with $G$, such that
$$
 \begin{split}
      \Big|\omega_N\big(G(f)T_N(O_1\cdots O_n)(\Phi) W\big)
       +\sum_{J\ne\varnothing}\pm\omega_N\big(
           C_N(G;O_J) T_N(O_{J^c})(f\otimes\Phi) W\big)\Big|
                          &\le C_{D_{\rm box},W,\Phi,f} a_N^{1/20}.  \tag{7}
 \end{split}
$$
Here the products with $C_N$ mean the insertion in the same starting exponent, taking the terms on $J^c$ in that exponent after exponentiation. All signs use one ordered list with $G$ first. For clarity one can define them by adjoining one odd variable for $G$ and extracting its coefficient together with the original source monomial in increasing source order, then converting to field order. This includes all profile derivatives on the joint test. The coefficients are independent of the omitted labels, spectator and test. In particular a set of supports with no common point has no such contact. For the $+1$ case take the period and depth onsets in (5).

Here is the construction. Assign $G$ weight $9/2$, run Columns (6) on each set containing $G$ from zero initial mixed remainder, and set its coefficient correction to zero at its prescribed reference. At the top use the resulting column coefficients and subtract the Taylor scalars of Columns section 5. Their sum in that set is $C_N(G;O_J)$. On the original labels alone keep exactly their given prescription. If using a subsequent common scalar change on those labels it multiplies the whole exponent, with its finite distributional bounds on each physical test. For sets containing $G$ one may keep the direct diagonal prescription just constructed. The order of the sublist construction and all anchors are fixed without consulting missing labels.

With $w_J=9/2+\sum_{i\in J}(\Delta_i-4)$ the bounds for the arrays and the coefficients of $G\cup J$ before summing sites are
$$
             C_{\eta,J,D_{\rm box}} M_{0,s}^{w_J-4+\eta} R_s^{-1/20}.
$$
Indeed exactly one input part of every forcing contains $G$. Apply (3) at the singleton. At a downward step the extra factor costs $L_{s+1}^{1/20}$ against the gain $C_j/L_{s+1}$ for a remainder with zero readings. In the upward coefficient sum it can only improve since $R_i^{-1/20}\le R_s^{-1/20}$ at $i\le s$. The product of the weight powers adds to $w_J-4$. This is the proof of Breaking (17), with the full invariant coordinates of Columns and the actual charges. The scalar Taylor remainder sums as $\sum_s M_{0,s}^{-9/10}R_s^{-1/20}=O(M^{-1/20})$ by the extra derivative, also for a negative budget by the first negative integral scalar weight. The bounded number of steps below the references and the actual divided estimate at any fixed level give (7) as in Positive products. The identity is linear in each occurrence of $G$, so its first-step weighted collar derivative occurs just once.

A term of weight $w'$ with $n'$ test derivatives has $w'=0$ or $w'\ge3$ and coefficient bounded by
$$
        C_{\eta,J,D_{\rm box}}a_N^{-\Delta-\eta},\qquad
        \Delta=w_J-w'-n'\ge0 .
$$
This follows by restoring the units $a_N^{w'-4}\rho_N^{n'}$ of the stencil and the corresponding scalar units. For the plus output, on integer monomial charges $q_i,q'$ and a representative $r$ of the equation charge, the further conditions are
$$
       T=(r+\sum_{i\in J}q_i-q')/(2h^\vee)\in\mathbb Z,\qquad
       \Delta\in\mathbb Z,\qquad
       \Delta\equiv\tfrac92+r/2-h^\vee T\pmod 2 .
$$
They follow from the inversion lift and exact cyclic action in Current (9). The signed action on all field and profile slots in the subtraction is essential. In particular odd $h^\vee$ permits another parity when $T$ is odd. This allowance makes no estimate of the leading coefficient itself.

## 5. Ward identity and conservation

Write $Y=T_N(O_1\cdots O_n)(\Phi)W$. In the $-1$ equation, by charge conservation only $Y^{(+1)}$ contributes. Apply Current (2) to the whole equation on that component. With $\mathcal J_N=-\mathcal D_N[w_N]/c_N$ this gives
$$
 \begin{split}
    \omega_N\big(\mathcal J_N(f)\,Y\big)
      ={}&-c_N^{-1}\omega_N\big(\delta^{q_N}_f Y^{(+1)}\big)\\
         &-\sum_{J\ne\varnothing}\pm\omega_N\big(
              C_N(G^{(-1)};O_J)T_N(O_{J^c})(f\otimes\Phi)W\big)
             +O_{D_{\rm box},W,\Phi,f}(a_N^{1/20}).
 \end{split}
$$
In this identity the variation includes both deletions of Current and the gauge-weight derivative is taken on the full weight at its zeros. A spectator differentiated through the Haar integration must have the required link derivatives or the separated support specified above. No variation of an arbitrary discontinuous function on a varied bond is asserted.

Take only a separated spectator, so the sum vanishes. The first term tends to zero at each fixed period by (11) of Microscopic words and the polynomial bound on $1/c_N$. The profile errors in passing from $\mathcal J_N$ to the normalized currents tend to zero by separation and the smooth test bounds. Choose limits of the finite unit vectors at every selected period and then in increasing period, refining the same subsequences. The estimates of Positive products on linear combinations and fixed observations pass the identity to (1).

The weight-$7/2$ lower test of Short distances proves that $J^u$ is nonzero. Write it in the scale coordinates of Short distances (2) as
$$
          J^u_\mu=\lambda_q O^{[q]}((\sigma_q S+\tau_q T)_\mu),
          \qquad |\sigma_q|^2+|\tau_q|^2=1,\quad \lambda_q>0.
$$
There is no lower odd field, and $E_q$ is scalar on this type up to $O(\epsilon_q^2)$. In the free theory the product rule, Bianchi identity and linear equations give $\partial_\mu S_\mu=0$. In contrast, $\partial_\mu T_\mu=F_{\mu\nu}\cdot\gamma_\nu\partial_\mu X$ on those equations. With nonparallel null momenta $p,k$, transverse polarization $e$ for $p$ with $e^2\ne0$ and $p\cdot k\ne0$, the spin symbol up to scalar has square
$$
                \big((p\cdot k)\slashed e-(e\cdot k)\slashed p\big)^2
                                          =(p\cdot k)^2 e^2 .
$$
It therefore acts nontrivially on the allowed spin polarization, and the reflected norm of this divergence is positive for a suitable bump. The reflected test uses only $T$ on derivatives of a separated bump. Apply (1) on the shrunk profiles, cancel the common derivative units and $\lambda_q$, and use (3)–(4) of Short distances. It follows that
$$
                              |\tau_q|\le P_q^C\epsilon_q .          \tag{8}
$$
Two independent conserved combinations would span all the scaled $T$ directions by invertibility at each $q$. This contradicts the same calculation with $\tau_q=1$. This proves the uniqueness claim, including independence of a subsequential coordinate choice once the functional and reference are fixed. Reflection gives the conjugate result.

Equation (8) concerns the direction at a running *physical* reference. Current (4) concerns the bare coefficients. Neither permits dropping a small bare mixing before transport. In particular (7) subtracts the terms required for the combined equation. A statement for the six separately multiplied microscopic contributions against coincident measured histories would require additional estimates.
