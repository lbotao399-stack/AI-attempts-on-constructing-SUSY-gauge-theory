# Link derivatives with a moving retained ket

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap C14.2 and C17.
Li Botao, operator. OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [retained (1)–(5)](overlap_division_retained_dec24.md)
through **9e5a84ac0279089755a51252f90d21f56bf3193f** and
[bonds (1)–(7)](overlap_division_bonds_dec24.md),
blob **0157b76ac8630424d3350289350ca878c2e59a84**.
The derivative for a path passage holds the next
gauge field and all the later fields fixed.
Its action on the first substitution cannot
be omitted.

## 1. A column estimate in microscopic units

Use the $B_s$ of variation §2 with the **raw**
first tree and the fixed output repair of
[integrand §1](overlap_occupied_integrand_dec24.md),
blob **2d7533f6e81eb64d8a9b608248764072445d4367**.
The coordinates differentiated here are entries
of the microscopic links before any gauge fixing.
Fix the tree choices and use the actual conditional
probability variables. For a microscopic slot $i$
write $(B_s)_{\cdot i}$ for its column on the
output. Write $\partial_e$ for one unit left
derivative at a microscopic bond $e$. Then
$$
 \begin{aligned}
  \sup_i \|(B_s)_{\cdot i}\|_1
       &\le C L^{-(5/2-1/100)(N-s)},\\
  \sum_{\substack{i\\\mathrm{microscopic\ slots}}}
                    \|\partial_e(B_s)_{\cdot i}\|_1
       &\le C_L L^{-(5/2-1/100)(N-s)} .                              \tag{1}
 \end{aligned}
$$
The bounds hold also with common absolute
entry envelopes. In the first line the constant
may depend on the fitted choices. In the second
line only $i$ at distance bounded by a fixed
$C_L$ from $e$ contribute. Two derivatives
at distance greater than $2C_L$ on the **same**
column are zero, increasing $C_L$ if necessary.

In fact the scalar convolution kernel at one
step has column sum $L^{-4}$ before multiplication
by $L^{3/2}$, by [variation §3](overlap_division_variation_dec24.md).
Follow the site kernels first in block operator
norm on spin and color. They are scalar kernels
times averages of orthogonal transports, with
the lifted signs. After multiplying them only
one change from block norms to entry sums is
needed, at the two ends. The accumulated wave
factor is at most $C L^{(N-s)/100}$ by
[trajectory §4](overlap_occupied_trajectory_dec24.md).
For the derivative, all later substitutions
are fixed. The first uses only a fixed number
of paths per entry at fixed $L$, a finite tree
and the smooth clipping at fixed repaired output
in [repair (1)](overlap_occupied_repair_dec24.md).
Its differentiated kernel has a bounded absolute
sum over both ends at $e$ for fixed $L$. All
other factors have their original gains. This
proves (1). For $s\le N/4$ the two bounds are
at most $C_L a^{9/5}$, since
$(5/2-1/100)3/4>9/5$ and $a=(n_0 L^N)^{-1}$.

## 2. Undivided differentiation

Keep $m$ original site coordinates in $I$,
a list of $k$ distinct bonds and $q$ prescribed
events of retained §2. Use the sparsity and
separation of bonds (1), also for the event
positions. Write $\partial_{\rm list}$ for the
derivative on the specified bonds, **not** on
the measure or the events. At the real fit,
$$
 \boxed{\displaystyle
 \frac1{\mathcal Z}\int \mathbf1_{\mathcal B}
                       \|\partial_{\rm list} T_{I,s}\|\,d\mu
 \le K_s'[C(1+m)^{13/100} y^{\varepsilon/2}]^m
                     y^{-k/16} e^{-c S_y^2 q}.}                    \tag{2}
$$
Here $y=x_N$, and the constant in $K_s'$ and the
positive rate $c$ can be adjusted. Bounded
field-dependent directions can be used after
the differentiation, with the fixed bound per
direction absorbed before the last gain.

We detail the two extra types of terms in
bonds §§2–5. Use output exterior variables
$\eta$ and the coefficient ket of retained §1.
For any fixed derivative on the substitution,
differentiating a row of $B_s$ replaces that
occurrence by a microscopic $X_i$ with coefficient
$\partial_e (B_s)_{\cdot i}$ in the output
variables. Summing the positions at once
gives exterior multiplication by that column
on the coefficient polynomial with one more
microscopic coordinate $i$. Indeed in each
ordered output subset moving the differentiated
letter to the front of the output list gives
precisely the alternating signs of left exterior
multiplication. The original $I$ stays in
front. For several derivatives choose their
order and insert their additional coordinates
in that order, with the column wedge in the
same order. Expanding its minors gives the
sum over all injections into the subset.
No second derivative of the same row entry
is needed by (1). Exterior multiplication by
a vector has Hilbert operator norm at most
its Euclidean norm. Thus a bond assigned
to this operation has price $C_L a^{9/5}$
and one extra microscopic coordinate in its
own fixed box. The calculation precedes
any absolute sum over the output coefficients.

For the other bonds use the partitions and
ordered resolvent estimates for (3) of bonds.
One can use a common microscopic Berezin
polynomial with the compensating contact
field of words §1 for **all** centered letters,
including the output variables. Differentiating
the quadratic form gives just the original
uncentered insertion there. The compensation
does not use $D$. Its contractions with
these new uncentered letters are implemented
by retaining the ordinary fine contact
when converting the new letters to centered
ones. In addition to the contacts of bonds
§2, one new uncentered letter at $u$ can
contact the output list. Its coefficient is
a wedge by the output column of $B_s$ paired
with the row of $C^{-1}$ at $u$, with the
sign of moving the letters together. This
follows either by the same subset expansion
or by differentiating the mixed contact
exponential in [insertions (2)](overlap_division_insertions_dec24.md).
There is no new contact between two output
letters, or between them and the original
centered coordinates. The output contact
costs $C_L a^{9/5}$ by (1), uniformly in
the length of the output word. These identities
can be used with the field-order phases of
bonds by keeping the common phase at each
output degree. Such a diagonal phase has
Hilbert norm one.

## 3. The local equation and the sum

Apply the error estimate of bonds §2 with
$H=\lfloor a^{-1/100}\rfloor$. For the
partitions with joined bonds or a long
resolvent tail, expand the contacts of the
extra uncentered coordinates. Each output
contact is bounded as one operation as in
§2. Every undifferentiated retained ket
now obeys retained (4) with all microscopic
lengths zero. The common point bound with
weights $(1+m+2k+q)^{-13/50}$ or the
separated event weights costs at most
$$
        K_s'\exp\{-c' H+C(1+m+k+q)
                               \log(2+m+k+q+y)\}.                  \tag{3}
$$
This includes the choices of which bonds
hit the column, the resolvent orders and
all pairings of the original or added
microscopic slots. Even if the microscopic
endpoints of an error are near an event,
one can drop all event tests for (3).
There is no factor counting output slots.
As in bonds (4), (3) is absorbed into (2)
by the gap between $a^{-1/100}$ and
$a^{-1/2000}$, including the flag powers.

In each remaining disjoint good box use
$R=\lceil y^{1/32}\rceil$ and (5)–(7) of
bonds. The equation $(G_R D\lambda)_u$
in that formula may now hit the output list.
Its covector is the row of $G_R C^{-1}$
on the fine arguments paired with $B_s$,
of norm at most $C_L R a^{9/5}$. The
other uncentered letter there remains
in the box, or itself makes an output
contact as in §2. The remaining internal
scalar when the equation hits that other
letter is still exactly the trace (7) of
bonds. It has the free color cancellation
**before** taking a norm on the output.
Cross-equation contacts between different
boxes and the tails of $B_R$ cost (3).
The additional coordinates from a column
derivative in another box are disjoint
from each local equation. For all other
internal choices of uncentered letters,
converting one to an output contact
costs the same small column factor. The
$B_R$ row and the differentiated operator
have bounded absolute sums there.
These estimates retain every choice,
including two distinct contacts into the
same output polynomial, where one uses
two exterior multiplications in order.

In retained (4) give the first $m$ labels
weight $(1+m)^{-13/50}$ with zero length,
and use the separated groups of sites §4
for the additions. In each group use one
or two surviving letters and a possible
flag as in bonds §5. A separated pair left
by the local equation uses the full gain
$(C b_N/R)^\theta$ when neither slot
makes an output contact. When just one
survives, take zero length on that slot
and the small column bound on the other.
A column derivative itself uses zero
length and weight one. After the fixed
sums, including the possible input
differentiations, the cost per bond is
at most
$$
 C_L y^\varepsilon
       \big\{(b_N/R)^\theta+R^3\tau(y)+e^{-cR}
                    +(1+R)a^{9/5}\big\}
             + C_L R^4 y^{2\varepsilon} e^{-c S_y^2}.
$$
This is at most $y^{-1/16}/2$ after delay.
The prescribed events give their original
exponential with a reduced rate. The
bounds hold in a single invocation of
retained (4) for the whole remaining
word, hence with just one $K_s'$. This
proves (2). It controls the ket, including
the slot signs, before testing it by an
operator that can depend on the full
history. It does not yet include a link
derivative of a conditional probability.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
