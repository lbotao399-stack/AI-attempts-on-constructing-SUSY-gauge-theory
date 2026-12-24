# Exact inverse transport on the fitted thermal history

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap C17, C14.2 and C18.
Li Botao, operator. OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [linear (1)](overlap_division_linear_dec24.md)
through **cee529a0bdf83c048b81efb8d16000209f8f4928**.
This is an inverse on the retained Taylor coefficients,
along the original finite history. The unmarked integration
uses all its own fitted parameters. We give the construction
for **smeared fields**. A projection at a coarse site must
account for the $L^4$ fine roots in its cell.

## 1. A family of columns fixed by the bare input

Use $w=7/2$ and $w=3$ separately throughout. Write
$P_w$ for the corresponding reading and $T_s$ for
the linear mapping with short scalar values removed.
For a linear direction of arbitrary norm one may use
a single nilpotent label of radius
$y^{-u}(1+b)^{-k}/\|G\|$ in the proof of linear (1),
when $G\ne0$, with $k$ large and fixed. This supplies
the small hit at every mask change. Cancel the radius
by linearity. Fix an output cover exponent $A>2$
for the bounds and leave intermediate reserves as in
[local §2](overlap_division_local_dec24.md).
After increasing $L$ the estimates hold also at
any of the finitely many larger fixed output exponents
needed below.

Take the raw stencil columns of
[insertions §2](overlap_division_insertions_dec24.md)
at each microscopic site, writing $U_N^o$ for that
map on the reading space. At the bare end its norm
for this linear construction means the bounded
stencil cost in linear §1, with the exceptional
part treated at first integration. At each later
step use the actual output arrays. For an output
root $o$ let $u$ range over the $L^4$ child roots
in its block. Set
$$
 \begin{aligned}
 B_s^o&=L^{-4}\sum_{\substack{u\ {\rm at}\ o\\\mathrm{children}}}
                              T_s U_{s+1}^u,\qquad
 M_s^o=P_w B_s^o,\qquad
 U_s^o=B_s^o(M_s^o)^{-1}.                                          \tag{1}
 \end{aligned}
$$
The principal columns are arrays **including**
the exceptional increments. At common short
balls, align entries before computing the
reading. Make all placements linearly in the
input array by choosing the same covers,
guards and mask prescriptions for a given
support and assigned root, independently
of the coefficient on it. Collect like entries.
This can be done in linear §§2–4 before
differentiating in a source. Thus sums and
subtractions below are in a single array
space at the root. As there, transport the
spin frames on each parent edge in the label
tree. Signs on paired legs cancel. For an odd
column, its incoming coordinate transforms
with the same sign as the odd reading.

In these frames the matrices $M_s^o$ are
independent of the root. Indeed at the bare
end the stencils are translates. The step
commutes with translating the coarse root by
one and all finer arguments by their corresponding
multiples, with the same lifted spin signs,
and with translating the tags and predicates.
All unmarked parameters are held fixed.
The averaged cell uses the full set of
offsets at every root. Induction proves
the assertion, including the case of a
translation of the origin across the seam.
Use $M_s$ for these common matrices.
Neither a common matrix for all **offsets**
nor invariance under a permutation moving
the thermal axis is needed.

We claim that (1) is well defined for every
number of steps and
$$
 \boxed{\begin{aligned}
  P_wU_s^o&=1,\qquad \|U_s^o\|_A\le C_A',\\
  \|L^w M_s-H_\tau\|&\le C_A'/L,\qquad
  \|M_s^{-1}\|\le L^{w+1/100}.                                      \tag{2}
 \end{aligned}}
$$
The first line at bare level refers to its
prescribed stencils. The matrix $H_\tau$ is
the scalar of linear (1) times the identity.
To prove (2), split any input $G$ into the
regular compact realization of $P_wG$ and
the difference, except at the bare end where
the actual raw stencils are the input. By
linear (1) and the bounded stencil costs,
$$
       \|T_s G\|_A+|u_s(G)|
       \le C_A L^{-w}\big(\|P_wG\|+L^{-1}\|G\|\big).                \tag{3}
$$
Here $u_s(G)$ is the added scalar from that
linear step. Suppose the preceding column
bound is $K$. Then
$\|L^w M_s-H_\tau\|\le C_A K/L$ and
$\|L^w B_s^o\|_A\le C_A(1+K/L)$.
Choose $K$ greater than $8 C_A$ and the
raw bound, then $L$ so the first error
is at most $1/4$ and $K/L\le1$. Delay
the lower coupling for $3/4\le H_\tau\le 5/4$.
The inverse of $L^w M_s$ has norm at most
two. Thus $\|U_s^o\|_A\le4 C_A\le K$, which
closes the induction. Absorbing two into
$L^{1/100}$ proves (2). The normalized matrices
also satisfy $\|L^w M_s\|\le2$.

## 2. The complement and its regenerated lower coefficients

For a rooted array $G$ remove its reading by
$G-U_s^o P_wG$. This operation is bounded by
a constant independent of depth and period.
If $P_wG=0$ at input, the outgoing remainder
and the outgoing reading obey
$$
 \left\|T_sG-U_s^o P_wT_sG\right\|_A+
       \|P_wT_sG\|+|u_s(G)|
                 \le L^{-w-1+1/100}\|G\|.                           \tag{4}
$$
This follows from the second line of linear
(1), increasing $L$ for the fixed constants
of (2). At a fixed root, a change $v$ of a
principal coefficient can be implemented at
the next finer resolution by adding
$L^{-4}U_{s+1}^u M_s^{-1}v$ at each child.
By (1) the aggregate on return is exactly
$U_s^o v$ with the accompanying linear scalar
recorded separately. In particular the cost
in the sum over all its finer preimages through
$r$ steps is at most $C_A' L^{(w+1/100)r}\|v\|$.
At a **single** preimage omit $C_A'$ for the
reading coordinate and use
$L^{-(4-w-1/100)r}\|v\|$.

The array with zero reading can be transported
by taking the complement each time. At the
$j$th step the removed reading has size at
most $L^{-(w+1-1/100)j}\|G\|$. When lifted
back $j$ steps its total cost is bounded by
$C_A' L^{-98j/100}\|G\|$. The sum from
$j=r\ge1$ is bounded by
$$
                C_A'\frac{L^{-98r/100}}{1-L^{-98/100}}\|G\| .       \tag{5}
$$
For this calculation the complement can be
a sum at many roots with its summed input
norm. Forward aggregation through parents
does not multiply that sum. The scalar in
(4) is extracted once and is not mixed into
a lower reading on subsequent steps. If
lifting a principal coefficient adds a scalar,
subtract that same scalar when matching a
full observable. Below, all such scalar terms
are kept in one common exponent.

## 3. The physical coefficients

For $s\le t$ let $C_{t,s}$ send an orientation
at $s$ to the orientation at $t$ before the
cell volume, so
$$
       C_{s,s}=1,\qquad
       C_{t,s}=M_{t-1}^{-1}\cdots M_s^{-1},\qquad
       C_{t,s}=C_{t,u} C_{u,s}\quad(s\le u\le t).
$$
The order is essential. The norm is bounded
by $L^{(w+1/100)(t-s)}$. The common reference
for a current with spin and plane coefficients
$v$ is its clover reading at spacing $a_0$,
coupling $2/\sqrt{x_*}$ from
[trajectory (1)](overlap_occupied_trajectory_dec24.md).
In stencil units per physical volume this is
$a_0^{-7/2}h t_0 v/(2/\sqrt{x_*})$.
Thus the current orientation in **(1) of
insertions** at the original bare coupling is
$$
 \boxed{\displaystyle
       L^{-7N/2}\,
       \frac{t_0\,g}{t_N(2/\sqrt{x_*})}\ C_{N,0}v .}                \tag{6}
$$
Indeed multiply this expression by
$a_N^{1/2} h t_N/g$ for the raw stencil.
The result is exactly
$a_N^4 C_{N,0} a_0^{-7/2} h t_0 v/(2/\sqrt{x_*})$.
The orientation includes all components
of both chiralities. Corrections are determined
at zero source once, independently of the
other tests. With constant transported tests
in one cell the resulting sum through any
part of the history is the exact column (1)
times the transported orientation and its
physical cell volume. This assertion is
local and does not prescribe a globally
constant antiperiodic spinor.

More generally for any fixed reference
column $v_0$ in the stencil units per physical
volume, the coefficient at resolution $s$
for a constant profile there is
$a_s^4 C_{s,0}v_0$. At a single coarse site
its norm is at most
$$
              a_0^4 L^{-(4-w-1/100)s}\|v_0\| .                    \tag{7}
$$
This covers independent $w=3$ bilinear
profiles with their own scalar extraction.
At every finite cutoff these are invertible
changes in the indicated linear spaces.
There is no assertion about the conservation
or transformation normalization of (6).
For a nonconstant profile and for products
one must control the change across each
cell and the connected contributions.
A product of the matrices in (6) alone
does not implement those contributions.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
