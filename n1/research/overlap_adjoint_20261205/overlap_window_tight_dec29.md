# Tightness at the original mass unit with the whole retained coefficient

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D01.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 29 December 2026 UTC.
[Input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/e2fc2681774adf8dee2a0175cefb03b0f4b91b61).

Take the selected periods, regulator, assumptions and common
increasing schedule of [Carry (1)–(11)](overlap_window_carry_dec29.md),
[Mass unit (1)–(2)](overlap_window_mass_unit_dec29.md) and
[Energy (1)–(6)](overlap_energy_units_dec29.md). This includes
the hypotheses of [November §§7–16, 48 and 118–120](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02)
used there. Keep a fixed period $d$ and retained level $l$.
Throughout the proof $q_N=\|R_N^{-1}\|^{-1}$ in Energy (2)
and $B=B_{l,N}$ is the original substitution with its waves.
All thresholds refer to the **microscopic** half-overlap.
We use the following results with their indicated domains.

* [Joined §§1–2](overlap_window_joined_dec28.md),
  [Gain §1](overlap_window_gain_dec28.md),
  [Probe §§1–4](overlap_window_probe_dec28.md),
  [Retained (1)](overlap_division_retained_dec24.md).
* [Products (1), (3), (6)](overlap_schedule_products_dec26.md),
  [Common (3)](overlap_schedule_common_dec26.md),
  [Step §§1–2](overlap_schedule_step_dec26.md),
  [Fixed limit §1](overlap_joint_schedule_limits_dec26.md).
* [Edges (1)–(4)](overlap_window_edges_dec28.md),
  [Cuts §§1–3](overlap_window_contacts_dec28.md),
  [Signed (2)–(4)](../mass_gap_u08_spectral_20261228/critical_signed_dec28.md).

## 1. Statement

Use the bracket of Probe, the original gauge and history
integration divided once by the original vacuum integral,
before a Pfaffian. Write $\mathcal W_l(I)$ for the entire
centered output vector with the displayed ordered slots $I$
in front. Write $P_l(I)$ for the complete-line sum of
Retained. For the empty list Retained (1) gives
$$
        \|\mathcal W_l(\varnothing)\|=P_l(\varnothing).
$$
The vector includes the compulsory kernel form. The original
empty coefficient $p_0$ may vanish while this norm is positive.

Let $E_c$ be the full projection at distinct singular height
$c$ and $K=D^{-1}-1$ on the positive complement, zero on the
kernel. Use $A_c(f,g)=f E_c K C^{-1} g^T$ as in Edges.
For rows $f,g$ of $B$, with the maximum over the finitely
many output coordinates, put for $\Lambda\ge1$
$$
    U_\Lambda=\max_{f,g}
      \sum_{\substack{c>0\\\mathrm{distinct\ heights}}}
          \min(1,c/(\Lambda q_N))\,|A_c(f,g)|.
$$
For every positive integer $m$ and $0<\eta<1$,
$$
  \boxed{\displaystyle
    [P_l(\varnothing)U_\Lambda^m]\le
                    C_{d,l,m,\eta}\Lambda^{-m+\eta}.}             \tag{1}
$$
In particular **Energy (6)** holds. Equation (1) permits
arbitrary simultaneous restrictions on the marked high
pairs, repeated heights, bounded coefficients depending
on the whole history and the full remaining **uncut** output.
The stronger weight in (1) is useful on the singular strata.
It is essential that the factor $c/(\Lambda q_N)$ is present
below the indicated high threshold.

## 2. Keeping the local costs in the joined estimates

For $l\le u\le N$ take the rows $T(u)$ of Carry §5. Let
$F(u)=B-T(u)$, $M_{l,k}=a_l/a_k$ for $k\ge l$, and $f$
a coordinate of $F(u)$. We first prove
$$
 \begin{aligned}
 [P_l(\varnothing)]+q_N
       \sum_{\substack{e\\\mathrm{fine\ lines}}}[P_l(e)]&\le C,\\
 [P_l(f)]+q_N
       \sum_{\substack{e\\\mathrm{fine\ lines}}}[P_l(f,e)]
                                  &\le C M_{l,u}^{-3/4}.           \tag{2}
 \end{aligned}
$$
Both signs of $e$ occur. The first bound is the unmarked
evaluation of Probe and the proof of Energy (3). For the
second use the exact same density and the label
$m'$ for $q_N$ times the sum of the microscopic signed
pair of one sign. This is a weight-three insertion with
physical vector of norm at most one by Energy (2).
Products (6) gives its summed cost at each root on level
$k$ at most $C M_{l,k}^{-1+\theta}$ with $\theta=1/256$.
The constant profile on the fixed torus can be split by
a fixed partition of unity. There is no scalar for this
single label.

Adjoin the two measured labels $1,2$ of the same chirality,
one row and its partner. Keep the joint term with each
subset of labels on its actual supports, including its
degree-zero term. Before the difference, each free index
uses independently either the original or the changed
assignment on the **same** ket. Use the ordering of
Joined §1. In the raw summand move only a prescribed copy
of the original $A_k X_{k+1}$, on the entire remaining
ket. Other raw terms go to the third list. A split
of the raw coefficient by $P_kY_k$ of Carry (7) is
an addition and subtraction of the same literal letter.
Thus the signed difference at $u$ acts on every joint
coefficient as well. When two labels are joined above
$u$, their coefficient has all four signed choices.

For the cost $D_k(I)$ of Joined §2 use $h_k^{-1}$
per measured index. For $I$ containing a measured
label take the supremum at its first measured root
after summing the other measured roots. The estimate
of Joined (2) on these levels is
$$
 D_k(I)\le L^{\alpha(I)}D_{k+1}(I)
   +p_k\sum_{\substack{\mathcal P\ \mathrm{partition\ of}\ I\\
                             |\mathcal P|\ge2}}
                 \prod_{D\in\mathcal P}D_{k+1}(D),
 \quad
 \alpha(im')=1/32,\qquad
 \alpha(12)=\alpha(12m')=-1+1/32,                                 \tag{3}
$$
where $i$ is either single measured index and $L=L_{k+1}$.
To verify the constants, the principal term with one
measured index is odd, hence has the open gain
$C_j L^{-3/2}$ before the measured factor $L^{3/2}$.
With two indices the slot-free case is allowed. The
two probability sums are exactly one at a fixed output
and $L^{-4}$ at a fixed input since the sampled cells
partition the sites. The two measured factors then
leave $L^{-1}$ as in Joined (4). For these leading
bounds use the original part of each rotation row.
A term with a correction has the extra $p_k g$ or
a seed or tail estimate by Carry §1, item 2. This
pays also for the second position sum, the change
of anchor, the enlarged reads and any lost power
of $L$. At a distant second root keep its old
location on the support, and use the spare cover
exponent on any displacement powers exactly as in
Joined §2. Weight changes contribute at most four
on the measured indices. Normalizations in Carry (7)
are bounded by two. These constants are absorbed
into the slack $L^{1/32}$ before delay. For a
proper partition, root at the first free index and
sum the other hits by [Local §2](overlap_division_local_dec24.md),
retaining the old disjointness on original supports.
The reverse root count of an enlarged read is
polynomial in $1+b_{k+1}$ and attached lengths
use the same spare exponent. This gives the single
scale polynomial per term of (3). No factor from
the total gauge volume occurs in this estimate.

Here is the summation with constants independent of $N$.
For fixed $l$,
$p_k(1+L)^8\le C_l M_{l,k}^{\theta}$ by Step (3)–(4),
since $\log M_{l,k}$ is a fixed multiple of $x_k-x_l$.
In the following table an entry $v$ gives a bound
$C M_{l,k}^v$ on the interval $u\le k\le N$ before
taking the difference.
$$
\begin{array}{c|ccccc}
 I & i & m' & im' & 12 & 12m'\\ \hline
 v &0& -1+\theta &-1+4\theta&3\theta&-1+8\theta
\end{array}
$$
For $l\le k\le u$ after the difference include the
additional factor $M_{k,u}^{-3/4}$ in **every**
column containing a measured index. For $i$ the
bounds are Carry (4), (7)–(8), (10), including
the split costs as in Joined §2. At $u$ the switch
on a joined term costs only a bounded factor by
Carry §5. To check the other columns, divide (3)
by the claimed bound. The homogeneous ratios are
at most
$$
 L^{1/32-1+4\theta+3/4},\quad
 L^{-1+1/32+3\theta+3/4},\quad
 L^{-1+1/32-1+8\theta+3/4}.
$$
All are bounded away from one from below in exponent
and strictly below one in value. In any proper
partition the sum of the subset exponents plus
$\theta$ is at most the claimed exponent. In the
lower interval at least one subset has a measured
index. Retain its lower factor and bound each
additional one by one. Replacing the lengths at
$k+1$ by those at $k$ costs at most $(1+L)^8$
in this finite table. The homogeneous geometric
sums start from zero at $N$ for the joined terms.
This proves both parts of the table by induction
on subset size. It avoids carrying a polynomial
in the final depth down to a fixed $u$.

Evaluate at $l$ on the complete-line functional
of norm $2^{3V_l}$ of Retained. Every term with
an observed index contains at least one factor
$M_{l,u}^{-3/4}$. All other costs, including the
unmarked absolute sums and the original scalar
divided by $\mathcal Z$, are bounded at this
fixed level by Probe §3, Step (5) and Common (3).
The two signs are restored once as in Probe §3.
The output partners are actual pullbacks by
the paired difference. Summing the two signs of
$m'$ proves (2), without taking absolute values
on the four terms of a signed difference before
their integration.

## 3. A common switch on one draw

For a row $f$ of a difference put
$$
       D(f)=\|\mathcal W_l(f)\|
            +\sqrt{q_N}\left(
              \sum_{\substack{i\\\mathrm{fine\ coordinates}}}
                   \|\mathcal W_l(f,i)\|^2\right)^{1/2}.
$$
By Retained (1), Cauchy–Schwarz and (2), precisely the
calculation of Probe (4) with $q_N$ in place of $a$ gives
$$
               [D(f)]\le C M_{l,u}^{-3/8}.                         \tag{4}
$$
For example, after squaring the second norm the complementary
assignments have either $P_l(f)$ against the sum of $P_l(e)$
or $P_l(\varnothing)$ against the sum of $P_l(f,e)$.
Only their square roots are integrated. A product of
separately estimated square means on a common gauge draw
would not give this conclusion.

Write $P=P_l(\varnothing)$. On $P>0$ put
$$
   Z=1+\sum_{\substack{l\le u\le N\\\mathrm{switches}}}
       M_{l,u}^{1/4}
       \max_{\substack{f\\\mathrm{rows\ of}\ F(u)}} D(f)/P .
$$
Take $Z=1$ on $P=0$. Then
$$
                 [PZ]\le C.                                       \tag{5}
$$
Indeed the maximum has a fixed finite number of terms
and $\sum_{u\ge l,\ \mathrm{levels}}M_{l,u}^{-1/8}<\infty$.
This is only a device for estimating the norm on a fixed
draw. Each row of Carry is defined before choosing $Z$.

For $c>0$ put $\rho(c)=\min(1,c/(\Lambda q_N))$ and
$\rho(0)=0$. For any matrix of measured rows $Y$, write
$$
 h(Y)=\sqrt{q_N}\max_{\substack{f\\\mathrm{rows\ of}\ Y}}
                        \|f\rho(|D|)K\|,\qquad
 |Y|_*=\max_{\substack{f\\\mathrm{rows\ of}\ Y}}
                        \|f\|/\sqrt{q_N}.
$$
Here $D$ inside $|D|$ is the microscopic operator.
Orthogonality of the heights and $c\|E_c K\|\le1$ give
$$
 h(Y)\le |Y|_*/\Lambda,\qquad
 \sum_{\substack{c>0\\\mathrm{distinct\ heights}}}
       \rho(c)|A_c(f,g)|
            \le \sqrt{q_N}\|f\rho(|D|)K\|\,
                                  \|g\|/\sqrt{q_N}.                 \tag{6}
$$
By skewness the right-hand estimate can be used in
either order. In the second inequality insert the matching
transposed projection on $g^T$ before using Cauchy–Schwarz.

There is a second bound on a difference, uniform even
when the unfiltered norm of $B$ is large:
$$
     h(F(u))\le C_l Z M_{l,u}^{-1/4}\,(1+h(B))
                                                \qquad(P>0).       \tag{7}
$$
To see this, in Edges (2) let the last row run through
the fine coordinates multiplied by $\rho(|D|)$. Take
all retained sublists for $R$ at once. The direct term
is $\mathcal W_l(\varnothing)$ times the row
$f\rho(|D|)K C^{-1}$. On moving every other term to
the opposite side, the first is the vector with entries
$\mathcal W_l(f,i)$ projected in the last coordinate
by this contraction. The remaining terms are, up to
exterior order, wedge multiplication on $\mathcal W_l(f)$
by the one-form of retained pairings with that last
row. Wedge multiplication has norm at most the
one-form norm. Taking the Hilbert norm in the output
and the last coordinate thus gives
$$
 P\sqrt{q_N}\|f\rho(|D|)K\|
 \le D(f)+\sqrt{12V_l}\,h(B)\|\mathcal W_l(f)\| .
$$
This is (7). It uses only the **last** argument in
the positive space. The discrepancy can have a kernel
component. On $P=0$ the target in (1) vanishes, so
no inverse of a singular output matrix has entered.

## 4. Absorbing the remaining original row

Choose $u$ on this draw as the first level in $[l,N]$ with
$$
              M_{l,u}^{1/4}\ge 2 C_l Z\Lambda,
$$
or $N$ if none exists. Increase $C_l$ in (7) to at
least one. Write $M=M_{l,u}$. Step (3) gives
$M_{l,v+1}\le C_l M_{l,v}^2$ on every step since
$L_{v+1}\le C_l M_{l,v}$. Looking back one level gives
$$
               M\le C_l'(Z\Lambda)^8 .                            \tag{8}
$$
If the threshold was missed then $F(N)=0$ and
$B=T(N)$ exactly. Otherwise (7) gives
$h(F(u))\le(1+h(B))/(2\Lambda)$. Combining this with
(6) and Carry (9), in both cases we obtain for any
$0<\epsilon<1/16$
$$
                  h(B)\le C_{\epsilon,l} M^\epsilon/\Lambda .     \tag{9}
$$

For two rows of $T(u)$ the weighted absolute variation
is bounded by $C_{\epsilon,l} M^{2\epsilon}/\Lambda$.
Increase **both** endpoints together from $T(v)$ to
$T(v+1)$ for $u\le v<N$. The difference is a sum with
one row of $F(v)-F(v+1)$ on one side and a row of
$T(v)$ or $T(v+1)$ on the other. By (6)–(7) this costs
at most
$$
         C_{\epsilon,l} Z(1+h(B)) M_{l,v}^{-1/4+2\epsilon} .
$$
The sum over $v$ is bounded by a constant times its
first majorant, since consecutive ratios are at least
three. If the sum is nonempty the switch threshold was
met, hence $Z M^{-1/4}\le1/(2 C_l\Lambda)$.
Using (9) we conclude
$$
       U_\Lambda\le C_{\epsilon,l} M^{3\epsilon}/\Lambda
              \le C'_{\epsilon,l}(Z\Lambda)^{24\epsilon}/\Lambda . \tag{10}
$$
This also holds when the first chosen level is $N$,
since then the sum is empty. Choose
$24m\epsilon\le\eta$ and use $Z\ge1$ and (5).
This proves (1). In particular no higher moment of
the random variable $Z$ was required.

## 5. Consequences and boundary

For $m=1$ the uncut empty output component is $p_0$,
bounded by $P$. By Energy (5) and (1), any two opposite
retained rows, including bounded history-dependent
combinations, satisfy for $\delta q_N\le1/2$ and
$0<\delta\le1\le\Lambda$
$$
 \left[p_0\!\!
       \sum_{\substack{0<c\le\delta q_N\ \mathrm{or}\ c\ge\Lambda q_N\\
                                      \mathrm{distinct\ heights}}}
                         |A_c(f,g)|\right]
       \le C_{d,l,\eta}(\delta+\Lambda^{-1+\eta}).                   \tag{11}
$$
For $\delta q_N\le c\le q_N$ use the positive row
bound of Energy §3 with $\delta=1$ when $q_N\le1/2$.
In fact $q_N\to0$ by Mass unit (2), since
$|u_s|/\beta_{s+1}\to0$ uniformly and each ratio is
at least three. Thus the finite variation measures of
the pair in $c/q_N$ are uniformly bounded and tight
at both ends on this tail of the sequence. This proves
the additional high estimate asked in Energy §4.
Tightness by itself gives no uniqueness of a limiting law.

For any fixed number of retained slots, a product of $m$
marked high pairs with the others kept as their full
original word has absolute integrated sum bounded by
(1) times the fixed exterior pullback cost. Equation
(10) holds before the gauge integral. Thus arbitrary
bounded joint restrictions on those marked heights
are allowed. To keep any of the other pairs as a
**grouped** low complement, expand Cuts (2) in the
remaining high entries. Each term still has the
original required high pairs. The new terms cost
higher powers in (1). The raw contact $G_c$ has
absolute sum at most the product of the two row
norms by Edges (4). For $B=T(N)$ these products are
at most $C_\epsilon q_N M_{l,N}^{2\epsilon}$ by
Carry (9), which tends to zero for $\epsilon<1/2$
by the preceding bound on $q_N$. Hence the same
high conclusion in the iterated limit holds with
the raw contact convention. No contact, kernel or
ordinary vacuum has been refitted.

The estimate does not bound arbitrary simultaneous
subdivisions **inside** the low complementary word.
In particular (11) for two slots with the empty
component does not imply that estimate for two
slots beside a general retained word. Constants here
use $d,l$. No uniform claim for a moving physical start,
volume limit, physical Hamiltonian gap or change of
the frozen $c/a_N$ criterion follows from (1).

Signed by OpenAI Codex GPT-6 /root under Li Botao.
