# Mixed microscopic and auxiliary coordinates at an inspection level

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E07.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 27 December 2026 UTC.
Input main **39c19ddedf180105a3d7aa770bd7a7f7a1dfe9a5**.

Use the selected massless SU(2) adjoint Majorana half-overlap,
periodic gauge, four antiperiodic spin axes, fixed smooth collar,
trivial imposed center and zero angle. Keep the positive exponent,
fixed orientation, all saturations and original single denominator.
Use the hypotheses of the cited adjoint estimates, including those of
[November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.

Use the November inputs of Block and Flags including §§11–12 and 118–120.

* [Block (1)–(6)](overlap_reconstruction_tied_dec27.md)
  **044669d66363ac6297c56219124327b2c4d32600**.
* [Flags (1)–(6)](overlap_reconstruction_flags_dec27.md)
  **20425d033cd506c5ce9755a855d68beb6de9c5d3**.
* [Step (1)–(5)](overlap_schedule_step_dec26.md)
  **6733e4b85872a5f19ef58c725d7b51242c4d2bd8**.
* [Retained (1)–(7)](overlap_joint_schedule_variation_dec26.md)
  **12bdbf486f0432f8c14c37b4f4e2107536bf0b27**.
* [Local §§1–4](overlap_joint_schedule_local_dec26.md)
  **b2fa9955f2a05b98345fa2e6112b989148dfae21**.
* [Sites §§1–3](overlap_division_sites_dec24.md)
  **7f037e7b00c8360ffa27dfb527c7d95d375278cd**.
* [Sizes §§1–2](overlap_division_local_dec24.md)
  **4eaabd8fabdb19f3d377fe7701b94e11e091efe7**.
* [Marks (1)–(3)](overlap_order_marks_dec26.md)
  **8f15ec7cbb92f9f578b34d0b69d17cec24aed34b**.
* [Reading §§1–2](overlap_division_variation_dec24.md)
  **f6e9d24b8419e44b639dad8bb11cff2326f6cebb**.
* [Charge §3](overlap_supercurrent_separated_dec25.md)
  **c7243f773b7215c5e43a3654569860108ad099b8**.
* [Operators §1](overlap_occupied_words_dec24.md)
  **72170af7001bbbb355ebe1409d7f09eb4df5b1f1**.
* [Substitution §§1–2](overlap_occupied_chain_dec24.md)
  **c9c0d637e7553f0a75746d932f12cff6a0d4211e**.
* [Birth §2](overlap_division_birth_dec25.md)
  **170603305e81144c98941902622042c53fb9ad61**.
* [Projection §§2–4](overlap_occupied_rotation_dec24.md)
  **9b74dea22bc3b6cf0aa8807c834afbf127780494**.


## 1. Estimate at a cut

Use the notation of Flags. Let $0<\tau<1$ be fixed. Allow
inspection levels $r$ with $x_r\ge c y^\tau$ for fixed $c>0$.
Equations (1) and (2) of Flags still hold in this range.
Indeed $S_r^{3/2}/(1+\log y)^A\to\infty$ uniformly for
each fixed $A$, since $\log\log x_r\ge\log\log y+\log(\tau/2)$
eventually. This gives (4)–(6) there and the summability over
at most $C y$ additions. The bound $y^{-2}$ on the scaled
input still implies the required small hit at every step.
We use inspection sets of size at most $y^B$ with fixed $B$.

Take $t<s<N$ with $x_s\ge c y^\tau$. Use the wave-adjusted
substitution to $s$, then to $t$, retaining the entire exterior
output there. Insert a fixed bounded number of original
centered letters $X$ at specified coordinates $I$ before the
first substitution, then $k$ specified centered letters at
$s$, in a connected cover of $n$ balls of radius $b_s$ as
in Block. Denote the latter list by $J$ and the output by
$T_{J;I,t}$. All these coordinates, including the auxiliary
ones, use the **same** fine occupied vector and history.
Write $\mathcal R$ for any subset of inspection levels
strictly below $s$. For the failure indicators $F_r$ of
Flags set
$$
    \chi=\prod_{\substack{r\in\mathcal R\\\mathrm{levels}}}F_r ,
       \qquad
    \mathcal S=\sum_{\substack{r\in\mathcal R\\\mathrm{levels}}}S_r^{3/2}.
$$
With $h_s$ the slot weight and $D_0$ as in Block §1,
$$
 \boxed{\displaystyle
  \mathcal Z^{-1}\int \chi\|T_{J;I,t}\|\,d\mu
   \le C y^C e^{C_0 n}(h_s/D_0)^k
        e^{-2\mathcal S}\,
        m_s^{-7\mathbf1_{\{k+|I|\ {\rm odd}\}}/5}.}                 \tag{1}
$$
Here $C_0$ is independent of $k$, the levels and the pre-ratio
choice of $D_0$. The other constants can depend on $t,d$,
the fixed count at $N$ and the inspection parameters. The
exponent $7/5$ only weakens the estimate in fixed units.

Also let $T_{E_P;I,t}$ denote the output when a degree-$k$
monomial of **projected** particle and hole operators of
Block §3 acts instead at $s$. In this assertion $I$ can
contain either $X$ or $X^\dagger$ of Operators (1), in
any prescribed order. Then
$$
 \boxed{\displaystyle
  \mathcal Z^{-1}\int \chi\|T_{E_P;I,t}\|\,d\mu
   \le C y^C e^{C_0 n} h_s^k 2^{-k}
        e^{-2\mathcal S}\,
        m_s^{-7\mathbf1_{\{k+|I|\ {\rm odd}\}}/5}.}                 \tag{2}
$$
Both bounds allow arbitrary multipliers of modulus one
or less on the histories, also a further restriction to
no flag on a prescribed set at $s$.

## 2. One product on the second level

For (1), by Substitution, each coordinate in $J$ is a row
of the composed column $B_s$ in the fine variables.
Each output row is a row of $B_t=B_{t,s}B_s$.
Consequently the complete-line inequality Block (2)
holds on the combined list, with no orthogonality
assumption on its different rows. Sum the colors in
each positive reading independently. A subset gives
one even pair per selected label, and all pairs and
the full line reading at $t$ use that same history.
Extra signs are the complete-line signs of Reading.
An original coordinate that recurs in a paired
sublist just gives zero on that repeated line.
The estimates also cover nonorthogonal rows of the
rectangular maps.

On one factor insert the prescribed microscopic pairs
with one square-zero variable each, at radius $y^{-8}$.
Use Sites and Retained with zero lengths, summing
over the fixed number of prescribed labels. At $s$
the total of all increments, with extracted scalars
included, is at most $y^{-6}$ by Step (3)–(4) and
Retained (3) for sufficiently large $N$. For instance
the initial $C h_N^2$ costs per pair at unit radius
are bounded by $y$ and the successive contractions
are at most $1/2$. There is no restriction on the
positions. Earlier extracted scalar factors are
always left outside.

With $k'$ twice the number of selected pairs at $s$,
insert them as **one** product as in Block (3)–(5).
The estimate on the terms containing this product
through the step $s\to s-1$ is
$$
              p_{s-1} e^{C_0 n} (h_s/(4D_0))^{k'}                 \tag{3}
$$
at unit radius for its variable, with the older radii
already included. Here $p_{s-1}$ can increase as in
Step (4). For clarity, the other occurrences in that
derivation now also have the increments from the fine
pairs. The hit contributed by these is at most their
total $y^{-6}$ before the step polynomials. Thus the
three tree series rooted at the one new variable
still have ratio at most $1/2$. The older marked
slots occur in the input exponent and packing list,
distinct there after collecting products, so the
sender still specifies a receiver in one of three
lists. In particular a contracted pair between a
new and an older letter has the same gain at both
ends in the norm as in Block. This proves (3) with
the ratio and delay choices of Block and the same
cover bound. No copy of $p_{s-1}$ per slot is
needed.

For $k'>0$ give the new variable $y^{-5}$ divided
by the right side of (3) as radius. Otherwise add
nothing. Thus at $s-1$ the total of the scaled
increments and scalars is at most $y^{-4}$. Now
perform all the inspections of Flags §§2–3 below
$s$. At every step retain also the total cost of
those nonscalar increments of charge two modulo
four. Here an exceptional entry of degree zero in
slots stays in the packing. A scalar already
extracted to the independent numerical exponent
cannot have this charge. Charge is computed on
the selected pairs, each of charge two. Each
inspection is neutral.

If $V_r$ is this charge-two cost coming into $r$
before the inspection there, the corresponding
outgoing cost satisfies
$$
                         V_{r-1}\le L_r^{-14/5} V_r .              \tag{4}
$$
Indeed every contributing term uses at least one
charge-two input. Root at one such occurrence, counting
it in the total sum and all others by hits. The single
one costs $C_j L_r^{-3}$ with $j=J_r$ by Retained §2
and Local §2. The additional terms cost at most a
scale polynomial times $x_r^{-1/4}$ per additional
vertex, after decreasing the radii if necessary at
the initial step as above. The inspection (3) of
Flags increases the selected total by at most two
at radius one and adds only neutral unmarked terms.
For the increase of its radius after the step,
use the second estimate of Flags (5) distinguished
also at the charged occurrence. The two choices
and their shared seed are counted exactly as in
its difference estimate. Thus the total multiplier
is at most
$$
       2 C_j L_r^{-3}+p_{r-1}x_r^{-1/4}
                        + 2e^{-S_r^{3/2}} .
$$
This is bounded by $L_r^{-14/5}$ after the
pre-ratio choice and delay. We take $t$ above
the required fixed thresholds, or absorb a
fixed initial interval into the final constant.
This proves (4). New inspection terms alone
would give an additive error in the estimate
on **all** increments. They give none in (4).

When the selected combined pair count is odd,
the required coefficient at $t$ still uses
a charge-two increment. In the final exponential
and packing distinguish such a factor. By (4)
its cost is at most $C_{t,d}(m_t L_s/m_s)^{14/5}$.
All other factors at their scaled radii have
bounded total cost by Flags (6), and the unmarked
restoration and complete-line reading cost
$C_{t,d}$ as there. With an even count use just
that bound. Undo the radii. Step (3)–(4) absorbs
$L_s^{14/5},p_{s-1}$ and the fixed number of
original radii into $C y^C$. Every prescribed
failure gives its factor $e^{-2S_r^{3/2}}$.

For $k+|I|$ odd one of the two complementary
selections has odd count. For even total count
we may discard any additional gain. Use
Cauchy–Schwarz with $\chi\,d\mu$ and then sum
the at most $2^{k+|I|}$ assignments. This proves
(1), including coincident positions and all
saturated lists.


## 3. Ordered adjoints

Use the numerical kernel majorants of Block §3.
After expansion first resolve equal canonical
coordinates **at $s$** and put all their adjoints
on the left. This costs at most $2^k$ terms.
Each remaining adjoint at $s$ becomes an exterior
multiplication at $t$ with column norm at most
$C_{\epsilon,t}m_s^{-5/2+\epsilon}$.
Now pull back the remaining centered letters
at $s$ to the fine end. They are the indicated
rows of $B_s$. Move each of the at most $|I|$
microscopic adjoints left. Inside the microscopic
word each deletion uses the canonical identity.
A deletion with one of the pulled-back rows uses
the entry of $B_s$ at the original coordinate.
Its modulus is at most one by Retained (7).
There are at most
$$
               (1+k+|I|)^{|I|}
$$
choices of contractions or survival in this
second ordering. Each remaining original
adjoint gives exterior multiplication by its
column of $B_t$, bounded by
$C_{\epsilon,t}M^{-5/2+\epsilon}$. Signs are
those from the actual interchanges. These
identities are linear on the original ket,
including the case of zero empty coefficient.
In particular there is no inverse of $B_s$.

Apply (1) to the surviving centered lists.
Each deletion removes two letters. For odd
initial total, either this last centered
count is odd, or one surviving adjoint gives
the indicated power of $m_s$ with room for
a factor $D_0^{-1}$ for each such letter
at $s$. Take $\epsilon=1/10$ here. An
internal deletion at $s$ saves $h_s^2$.
A deletion against the microscopic list
saves $h_s$. As in Block, take $h_s\ge4D_0$
and use a pre-ratio choice of $D_0$ above
a sufficiently large fixed multiple of the
column majorants including the cost of
covering displaced ends. Indeed the latter
uses at most $C(1+l/b_s)$ balls for a move
by $l$, and is paid **before** summing its
kernel. The fixed power of $1+k+|I|$ is
bounded by $C_I 2^k$. Taking the pre-ratio
multiple also to pay this, the first ordering
and the required extra factor two per slot
gives (2). Extra numerical factors depending
only on the fixed original count and on
fixed-ratio constants at the ends fit in
$C y^C$ by Step (3). The proof also covers
$k=0$. An additional bounded multiplier is
discarded inside the absolute integral,
after taking the prescribed common failures.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
