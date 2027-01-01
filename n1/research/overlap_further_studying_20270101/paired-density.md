# Changing the preparation on a fixed side with variable block ratios

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. This is a quantitative analogue of
[Vacuum (7a)–(7d)](../overlap_adjoint_20261205/overlap_vacuum_energy_zero_dec26.md)
for the increasing schedule and **undivided ket densities**.
There is no intermediate scale to choose. It applies to each of
the two extra geometries in [Periodic testing](periodic-testing.md),
at fixed $d$, using the corresponding spin signs in all the steps.

## 1. A summation with a rate in both distances

Let $u_s>0$, $u_{s+1}\ge3u_s$ and $B_s\ge1$, with
$\log B_s=o(u_s)$ uniformly on the histories. Let $N$ be the
fine depth. Suppose for $0\le s\le N$
\[
   x_s\le C e^{-c u_s},\qquad
   x_s\le B_s(x_{s+1}+2^{-(N-s)})\quad(s<N)
                                                                    \tag{1}
\]
for nonnegative $x_s$. For every $0<\gamma<1$,
\[
       x_s\le C_\gamma e^{-c(1-\gamma)u_s/2}
                              2^{-\gamma(N-s)} .                    \tag{2}
\]
In fact subtract the propagated input, replacing a negative
difference by zero. The remainder is at most the minimum of
$C e^{-c u_s}$ and $B_s2^{-(N-s)}$. Bound that minimum by
their weighted geometric mean with weights $1-\gamma,\gamma$.
Keep coefficient $B_s$ on $x_{s+1}$ without taking its power.
The top term uses the first bound alone. Iterating gives
\[
 C'\sum_{j=s}^N e^{-c(1-\gamma)u_j}2^{-\gamma(N-j)}
                              \prod_{i=s}^j B_i .
\]
For any $\delta>0$ the product is at most
$C_\delta\exp(\delta u_j)$ by summing the geometric tail
of $u_i/u_j$ and keeping finitely many initial constants.
Choose $\delta=c(1-\gamma)/4$. The factors $2^{\gamma(j-s)}$
are summable against a further quarter of the exponent,
uniformly in $s$. This proves (2).

If $V_s/V_0=M_{0,s}^4$ and $\log M_{0,s}=o(u_s)$, then
\[
               \sum_{s=0}^N V_s x_s
                              \le C_\gamma V_0 2^{-\gamma N}.         \tag{3}
\]
Thus one can sum scalar differences **after** multiplying by
the number of sites. The analogous estimate starting at any
fixed $l$ with $V_l$ and $N-l$ follows likewise.

## 2. Four unmarked integrations

Here are the precise local analytic inputs to the application.
Use [Common (6)–(7)](../overlap_adjoint_20261205/overlap_schedule_common_dec26.md)
and the fixed-list lift and absolute one-step estimates of
[Functional §2](../mass_gap_20261227/gap_periodic_functional_dec27.md).
Use [Reflection §§2–4](../overlap_adjoint_20261205/overlap_schedule_reflection_dec26.md)
for the paired preparation, including the fixed-list estimates
with the weight $W_s$ and the extra mass coordinate. In particular
the one-step estimates must hold on the actual common arguments
with the small winding leftovers left in the exponent. These
are conditional inputs on integration and preparation, not just
bounds on the final fitted wave. All numerical fits are from
the larger selecting AP box, called $L$ here. Let $D$ stand
for one side-$d$ geometry with the same gauge boundary and
either AP or periodic spin. Its parameters are those of $L$
with **no** new fit. Subscripts $0,1$ below denote ordinary and
paired preparation, respectively. They do not denote scale.

For each of $L_0,L_1,D_0,D_1$ use the unmarked arrays at level
$s$ in the actual slot weights, including gauge terms, flags
and discarded long lists in difference estimates. Write
$A_s^{P,i}$ for these arrays and $v_s^{P,i}$ for the scalar
per site extracted in the step to that level, including the
bare startup at $N$. Here $P=L,D$ and $i=0,1$. Use compatible
lifts to compare the two periods, and set
\[
    u_s=(n_s/b_s)^{3/4},\qquad n_s=d/a_s,\qquad V_s=n_s^4.
\]
Assume the delays and side requirements of Common (7) at $d$.
Include all fixed polynomial losses of a step in $B_s$.
In particular $\log B_s=o(u_s)$, since the logarithms have
the bound $C\log x_s(1+\log\log x_s)^{1/10}$ there against
$u_s\ge(\log x_s)^{3/2}$, with $x_s$ the running inverse
coupling in that notation. Also $\log M_{0,s}=o(u_s)$ by
$u_s\ge u_0 M_{0,s}^{3/8}$. In §1 only, $x_s$ was a cost.

Define the per-site scalar difference
$\delta v_s^i=v_s^{D,i}-v_s^{L,i}$. With $P_s$ the copying
operation for the common lists from $L$ to $D$, take for the
cost in (1)
\[
 \begin{split}
  x_s={}&\big\|A_s^{D,0}-A_s^{D,1}
              -P_s(A_s^{L,0}-A_s^{L,1})\big\|\\
        &+|\delta v_s^0-\delta v_s^1| .
 \end{split}                                                        \tag{4}
\]
Use the same cut of the paths for both preparations, padding
a missing entry with zero. The copying operation here retains
the common lifts with their actual frame signs. It can discard
long records, provided both discarded costs are included in
the **individual** side estimates below. It has bounded norm
on the common records in rooted units. Use the full difference
of the two $D$ arrays in (4), including differences of their
long records.

For the first bound in (1) compare $L_i,D_i$ separately.
On a nonwinding list the real spin character is removed by
the frame signs. Periodic spin needs no extra conjugation
of fundamental links. The winding tails for inverse and
logarithm series, including changes of stationary kernels,
give the common-list induction of Functional §2. For the
paired side the heat startup has the same property. The
expansion in powers of $1-H^2/256$ in Reflection §2 has a
geometric majorant $C_j(1+k)^{C_j}q_1^k$, $q_1<1$, in
degree $k$. A winding term has $k\ge c n_N$ up to one
additional Wilson factor. For the scalar omit its common
zero-length part and pay the heat time on the remaining
terms, as in the trace estimate there. The delay and the
reserved exponential absorb the polynomial factors. The
mass stencil is local. At lower levels the paired residual
is measured in $W_s$ with bounded neighboring ratio.
The absolute one-occurrence estimate uses the full short
constant without imposing the mass or wave zero on $D$.
All longer hits use the smallness of the lifted difference
in the regular or assigned exceptional norm. Thus the same
recurrence bounds each individual side difference and its
emitted scalar by $C e^{-c u_s}$ after reducing $c$. In
particular the estimate of (4) needs no mixed derivative
in a change of boundary conditions.

For the second bound use **only one geometry at a time**.
The array differences on $L$ are at most a fixed step loss
times $2^{-(N-s)}$ by Reflection (9). This holds also for
the numerical parameters of its two fits, with step losses
allowed. At $s<N-1$ the two integrations on $D$ use the
same step with different inputs. Vary the input on the full
actual lists including the two small side differences, as
in the absolute estimate above. The first occurrence on a
difference need not vanish at zero momentum. With the fixed
power loss for this occurrence and for varying the numerical
data one obtains
\[
 \|A_s^{D,0}-A_s^{D,1}\|+|v_s^{D,0}-v_s^{D,1}|
 \le B_s\big(\|A_{s+1}^{D,0}-A_{s+1}^{D,1}\|+2^{-(N-s)}\big).
\]
The analogous estimate on $L$ controls its emitted scalar,
even though the **total** preparations can have very different
constants. Use (4) at $s+1$ to bound the $D$ input and use
Reflection (9) once more. This gives the second bound of (1)
on enlarging $B_s$. At $s=N-1$ the first bound suffices
directly. The role of keeping short fits and selectors fixed
on $D$ is that the steps need no regularity in a discrete
choice when applying this estimate.

## 3. Scalar compensation and fixed observations

For $P=L,D$ let $U_l^{P,i}=\sum_{s\ge l}V_s v_s^{P,i}$
where the $V_s$ refer to the **smaller** box in both sums.
Write $\mathcal H_l^{D,i}$ for the undivided ket density
at level $l$. Define
\[
              f_l^i=e^{-U_l^{L,i}}\mathcal H_l^{D,i}.
\]
Then on every fixed resolution $l$, for any $0<\gamma<1$,
\[
       \|f_l^0\|_\infty+\|f_l^1\|_\infty\le C_{d,l},\qquad
       \|f_l^0-f_l^1\|_\infty\le C_{d,l,\gamma} 2^{-\gamma(N-l)}.
                                                                    \tag{5}
\]
Indeed first take out each geometry's own scalar. The
normalized reference wedge on $D$ is the same on both
preparations. The rooted array sizes and the graph and
gauge estimates in Reflection §4 bound the densities by
$\exp(C_l V_l)$. A difference is bounded by that constant
with a larger $C_l$ times the unmarked array and parameter
differences, by distinguishing one changed entry. At fixed
$l$ these differences have the rate of (5) by (2),(4)
and Reflection (9). The scalar to be restored is
$\exp(U_l^{D,i}-U_l^{L,i})$. Its exponent is bounded by
the individual side estimate summed with $V_s$. The difference
of the two exponents has exactly the bound (3). Multiplying
the estimates proves (5), including if the integrated vacuum
is zero.

One may equally compensate to level zero with the respective
$L$ scalars, paying the finite levels below $l$ with (9) and
the one-step bounds. Thus (5) also compares any fixed retained
word with the **same physical** insertion on either preparation,
including profile subtractions. At fixed $l,d$ use the bounded
operator sum of [Products (12)](../overlap_adjoint_20261205/overlap_schedule_products_dec26.md).
If a history below $l$ is read, telescope its finitely many
normalized gauge draws and exterior substitutions as in
Reflection §4. Their differences cost $C_{d,l}2^{-(N-l)}$.
The result is an absolute estimate, with the original bra
only once. Neither the unknown periodic denominator nor a
physical mass regularization enters. In particular on the
AP side of Periodic testing this supplies the first change
of preparation at each retained start. On the periodic side
we will need only the two separated mass labels.

The argument requires the indicated unmarked local estimates
for both preparations with the same holds. It does not justify
these estimates from a bound on the difference of two
partition functions.
