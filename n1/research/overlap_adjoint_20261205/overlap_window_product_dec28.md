# An upper product with a power gain and an exponentially matched single letter

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D01.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 28 December 2026 UTC.
Input **0d885a28e2f89f4707b4de32a0047c9556264647**.

Use the massless adjoint SU(2) half-overlap of
[Four signs §§1–3](overlap_spin_limits_dec25.md),
blob **c6e4c1918bb588a343d9d1e9d32e0a35983d266a**.
Take the actual smooth gauge collar and Wilson weight,
periodic gauge links, all four antiperiodic fermion seams,
one Majorana field, the fixed positive-exponent orientation,
angle zero, trivial imposed center and the selected common
trajectory of [Vacuum §2 (9)](overlap_order_vacuum_dec26.md),
blob **1ef67351493cd6eb3b4f2c9c4fcc570035972204**.
Use the fixed four-box scheme and fixed odd $L$, at each fixed
selected physical period $d$, throughout the chosen sequence
$N=N_j$ after its onset. All estimates below are conditional
on the indicated analytic inputs, including the assumptions
of [November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02)
§§7–16 and 118–120, PDF blob
**693327be07b624cd7c98344da10f6c6bab533fbb**.

* [Comparison (5)](overlap_window_rows_dec28.md)
  **b11e4cf115877af6003019e9922ba34fba8ebaf1**.
* [Isometry (1) and (5)](overlap_window_isometry_dec28.md)
  **e5e39506ee4c2425cce3bf2e9c3134696f238e59**.
* [Residue (1)–(5)](overlap_window_residue_dec28.md)
  **e08b59dfaa21e4ccb333578842df85f11ac1c89e**.
* [Odd (1)](overlap_window_odd_dec28.md)
  **bece035261b49dfe6869f1fc7a34ea21c4510a37**.
* [Return (1)–(3)](overlap_window_return_dec28.md)
  **f1d7825d4e8fa289f9b020d3557fb16fbfb5080a**.
* [Thread §§2–5](overlap_window_thread_dec28.md)
  **9dd6cd74c44df61fbc8a841018c1d9833b64a798**.
* [Chain (2)–(4)](overlap_occupied_chain_dec24.md)
  **c9c0d637e7553f0a75746d932f12cff6a0d4211e**.
* [Integrand §1](overlap_occupied_integrand_dec24.md)
  **2d7533f6e81eb64d8a9b608248764072445d4367**.
* [Births (1)–(3)](overlap_window_births_dec27.md)
  **e8ac851cc4f28900c49ad6a8e7790190d3a6fef2**.
* [Running §§1–3](overlap_order_running_dec26.md)
  **ba6bc61899545c7db2ba84f64bdcf0d81f561da5**.

## 1. Reading and resetting one coefficient

Let $s<r<t<N$, $r=\lfloor t/2\rfloor$ with $s$ fixed
and $t$ tending to infinity. All marks here are
translation families in the paired space of Odd.
Use a block for each chirality. All matrices act
on the **left** of the coefficient in its measured
spin index and extend by the identity in color.
Write $P_j=P_j^\natural$ for Residue (3) and
introduce the bounded projection
$$
        Q_j Y=Y-(P_j Y)X_j
$$
on the space including the raw summand, where
$X_j$ is the unit raw column. The subtracted
term is placed in the raw summand. It acts on
the left of the whole evaluated density.
$P_jX_j=1$ exactly, including at finite side.
All projection norms can be fixed before the
ratio by Residue (4). Increase $L$ as in Odd,
before $h$ and delay, so that
$$
       \|Q_j\mathcal L_j(V)E\|\le\tfrac12 L^{-3/4}\|E\|
           \quad(P_{j+1}E=0,\ V=A_j,T_j).                          \tag{1}
$$
This is possible since the constant times $L^{-1}$
in Odd (1) is fixed before the ratio.

The basic identity that permits use of $X_j$ is
$$
       \mathcal C_j\, (A_j X_{j+1})\,v
                        = X_j\,\mathcal C_j v                       \tag{2}
$$
for **every** ket $v$, by Chain (4) with the fitted
wave of Integrand. It holds for each row before
averaging the links. We use (2) only on a declared
copy of a full raw column. A second raw term as
part of an error may instead be sent into
$\mathcal L_j$ with its entire third list.
The two operations need not give identical array
coordinates. Each represents the exact corresponding
word. Keeping this distinction allows the comparison
to use the kinetic fit of the original substitution.

## 2. Deterministic choice of the matrices

Start at $N$ with one raw column and $E_N=0$.
For $N-1\ge j\ge t$ define in descending order
$$
 \begin{aligned}
    Y_j&=U_j+\mathcal L_j(T_j)E_{j+1},\qquad
      D_j=1+P_jY_j,\\
    V_j&=D_j^{-1}T_j,\qquad
      E_j=D_j^{-1}Q_j Y_j .                                        \tag{3}
 \end{aligned}
$$
$U_j$ is the actual difference in Return §1.
All matrices $D_j$ are computed on the integrated
coefficient arrays of the given trajectory. They
are constant over positions and independent of
the sampled history used to evaluate the measured
product. They can depend on $j,N,d$. By induction
they are quaternionic by Residue §2 and the paired
choices of all transfers in Odd and Isometry.
The measured product from $N$ to $j$ with factors
$V_i$ has single marked coefficient
$$
                             X_j+E_j .                              \tag{4}
$$
Indeed take $T_j X_{j+1}=A_j X_{j+1}+(T_j-A_j)X_{j+1}$.
Pull the first term outside the substitution by (2).
The second gives $U_j$. Integrate the entire error
by the ordinary single marked step of Odd. After
left multiplication by $D_j^{-1}$ the sum is (4),
since the added and subtracted copies of $P_jY_j$
multiply the same raw $X_j$. This is an equality
of insertion rules on the unmarked output. It
requires no representation of all raw operators
by projected one-slot polynomials.

For $t$ sufficiently large on the chosen scheme,
uniformly in $N$,
$$
 \begin{aligned}
    P_j E_j&=0,\quad \|E_j\|\le C_{L,h}/x_j,\qquad
                  \|D_j-1\|\le C_{L,h}/x_{j+1},\\
    \log\|D_j^{-1}\|&=-\delta_j/\beta_{j+1}+o(x_{j+1}^{-1})
                                      \quad\text{on each block}.
 \end{aligned}                                                       \tag{5}
$$
For the induction suppose $\|E_{j+1}\|\le K/x_{j+1}$
and its reading is zero. By Return (1) and Odd (1)
$$
   \|P_jY_j\|\le (C_{L,h}+\epsilon_j K)/x_{j+1},\qquad
   \|Q_jY_j\|\le (C'_{L,h}+\tfrac12 L^{-3/4}K)/x_{j+1}.
$$
Choose $K\ge4 C'_{L,h}+1$ first and then $t$ large
enough that every inverse exists with norm at most
two. This proves the first line, including the zero
by the left action in Residue (3). For the second,
on one Weyl block a quaternionic matrix $1+G$ satisfies
$$
              (1+G)^*(1+G)=(1+2\varphi(G)+\|G\|^2)\,1
$$
where $\varphi$ is as in Return. Thus the negative
logarithm of its singular value is
$-\varphi(G)+O(\|G\|^2)$. Take $G=P_jY_j$ and use
Return (1), with $\epsilon_j K/x_{j+1}=o(1/x_{j+1})$.
This is the point at which the second bound in Odd
is used. A fixed $C/L$ in place of $\epsilon_j$
would occur against a constant depending on $L,h$
and would not justify the sign.

## 3. Product estimate on every history

For some $\gamma>0$ and $C<\infty$ independent of
$t,N$,
$$
             \| V_t\cdots V_{N-1}\|^2
               \le C\frac{a_N}{a_t}
                          \left(\frac{1+t}{1+N}\right)^\gamma .     \tag{6}
$$
Use (5), the deterministic bound of Isometry (1)
and the original wave relation of Residue (2).
After removing $L^{-1/2}$ the logarithm of the
step norm in a given chirality is bounded above by
$$
   -\frac{b_{X,j}+\delta_j}{\beta_{j+1}}
          +\tfrac12(w_j-w_{j+1})+o(x_{j+1}^{-1}).
$$
This holds as a multiplicative upper bound also
on a zero matrix. The $w$ terms telescope with
bounded endpoints. By Isometry (5) the numerator
is at least $c\log L$ on both blocks. The coupling
is positive and comparable to $x_{j+1}$ uniformly
by Running. Thus at fixed $L$ the first and last
terms together are at most $-c_L/(1+j)$ for all
sufficiently large $t$. Sum and use the integral
bound for the harmonic series, then square. This
gives (6). No commutation of the matrices in the
different steps is needed.

## 4. Matching to the unmodified lower interval

The energy estimate in Comparison does not follow
from (6) alone. We need the original lower factors to
carry an exponentially small **difference**. We
first establish this at the single mark level.

Continue (4) below $t$ using $A_j$ on the measured
end. Write the propagated mark as $H_j X_j+F_j$
with $P_j F_j=0$. At $t$ start with $H_t=1$, $F_t=E_t$.
For $t-1\ge j\ge r$ set
$$
 \begin{aligned}
       F_j&=Q_j\mathcal L_j(A_j)F_{j+1},\\
       H_j&=H_{j+1}+P_j\mathcal L_j(A_j)F_{j+1}.
 \end{aligned}                                                       \tag{7}
$$
Here $A_j$ is spin blind. Hence (2) transports
the entire $H_{j+1}$ exactly. This computation
uses no positivity of a transferred ket.
By (1) and (5)
$$
        \|F_j\|\le C_{L,h}x_t^{-1}L^{-3(t-j)/4},\qquad
        \|H_j-1\|\le C_{L,h}/x_t .
$$
The latter estimate sums the geometric series
using Odd (1) and bounded $P_j$. Define
$$
          M_t=H_r^{-1},\qquad
          T_{t,N}=M_t V_t\cdots V_{N-1}.                            \tag{8}
$$
This matrix $M_t$ is again quaternionic in each
block and has norm at most two for large $t$.
It commutes through the original spin-blind
lower factors. Consequently the single mark
for the **difference** between $B_{t,N}$ and
$T_{t,N}$ at $t$, propagated with the original
factors down to $r$, is $-M_t F_r$, of norm
at most $C L^{-3(t-r)/4}$. More precisely at
an intermediate step it is
$$
           (1-M_t H_j)X_j -M_t F_j .
$$
Since $1-M_t H_j=M_t(H_r-H_j)$, the same geometric
bound from $j$ in (7) gives
$$
       \|\text{single difference at }j\|
                 \le C L^{-3(t-j)/4}\qquad(r\le j\le t).            \tag{9}
$$
This stronger bound is useful before the exact
cancellation at $r$. At and below $r$ one may
send the whole remaining difference into the
linear marked step of Odd. Its norm multiplier
at each such step is bounded by a constant
fixed before $L,h$. We may require it below
$L^{1/32}$ on the scheme.

Equation (8) supplies the first line of Comparison
(5), including its allowed bounded change at $t$.
The estimates concern a single mark and by
themselves give no estimate of a square. One
must still keep the pieces in which two marks
joined before reaching $t$ or $r$, including
all scalar contributions.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
