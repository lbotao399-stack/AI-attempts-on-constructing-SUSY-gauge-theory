# Decay of the original gluino equation on the retained output

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E07.2 and E10.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 28 December 2026 UTC.
Input main **f9433a47e12cd92df7b35e210f1693d0f94c918f**.

Use the selected massless SU(2) adjoint Majorana half-overlap,
periodic gauge, four antiperiodic spin axes, fixed smooth collar,
trivial imposed center and zero angle. Keep the positive exponent,
fixed orientation, all saturations and original single denominator.
Use the hypotheses of the cited adjoint estimates, including those of
[November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.

* [Ward (3) and (11)](overlap_local_ward_limits_dec28.md)
  **09e40adbad22748f243e378db158a8379f133ea9**.
* [Tree (1)–(2)](overlap_deletion_tree_dec28.md)
  **44dc7d9495461c004df368a0f6532156cfef6f10**.
* [Transfer (1)–(3)](overlap_deletion_transfer_dec28.md)
  **8ac2cac9cc46c2b6be766239893841e35dd7e1c5**.
* [Product (1)–(3)](overlap_deletion_product_dec28.md)
  **3f366fb7db1eace873935771c704eee5172b7592**.
* [Scalar (1)–(7)](overlap_equation_scalar_dec28.md)
  **79e6063d5b4a42716f1f194a244271719432d972**.
* [Products (1)–(11)](overlap_equation_products_dec28.md)
  **c4b120b2973f67b1abafc546cf7f96de0f134bde**.
* [Deletion (1)–(6)](overlap_retained_deletion_dec28.md)
  **7ca6b569683ff28e9a5744b371f5eec95c9c5f27**.
* [Contact (1)–(2)](overlap_composite_contacts_dec25.md)
  **02e29204efe6f5ff3735143eb36d3046fb870056**.
* [Window (1)–(4)](overlap_gluino_window_dec27.md)
  **143292b31c0dcf22f2c15ca0c69f3e392a8d90aa**.
* [Moments (1), §4](overlap_gluino_moments_dec27.md)
  **ca5ca3d599f92fbbe5b6d59509c4f6e8c83b3940**.
* [Rank (3)–(7)](overlap_gluino_rank_dec27.md)
  **76b427dfbee7982027d47cee8a6b7d04c1da9512**.
* [Modulus (1)–(3)](overlap_absolute_modulus_dec27.md)
  **64b90e0074fa9b9a9a95203aedb9696c237441f2**.
* [Coefficients (1)–(2)](overlap_equation_coefficients_dec27.md)
  **0a46259bb8712ea3a6703948eb1bdb45b4abc0fb**.
* [Common (1)–(4)](overlap_schedule_common_dec26.md)
  **c07cdcd69795530093b3566ba10ce8640ca61923**.
* [Variation §§1, 4–5](overlap_joint_schedule_variation_dec26.md)
  **12bdbf486f0432f8c14c37b4f4e2107536bf0b27**.
* [Transport §§1–3](overlap_microscopic_marks_transport_dec26.md)
  **286cb32a18c186b232083936c10b49cb99eee797**.
* [Breaking (1), Lemma 1](overlap_schedule_breaking_dec26.md)
  **0992360b2935d173f30409d694a615f25f76e188**.
* [Regular (1)–(2)](overlap_channel_regular_dec27.md)
  **6393df347b18e59c4a1f82137f14bf22df8dbb6d**.
* [Rotation §2](overlap_occupied_rotation_dec24.md)
  **9b74dea22bc3b6cf0aa8807c834afbf127780494**.
* [Weights (1)–(3)](overlap_regulator_weights_dec27.md)
  **56cc8e48f68d61a2cff39613d2a56eb4ef582ecc**.


## 1. One fixed test

Use the same selection and scalar definitions
as Scalar §1, imposing the finite choices of
Product **before** Common and the selection
of Coefficients (1). In particular keep the
almost-every-coupling and zero-energy selections.
For a fixed interior level $q$ of Window (1)
use the retained level $s$ there. Keep the
profiles and spin components of Moments (1),
Rank (3), and the physical null vector $U_*$
of Scalar. Write $d$ for a selected period
and $N$ for the microscopic depth. The bare
inverse coupling $\beta_N$ and the functional
$\beta_N(U_*)$ of Scalar are distinct. Keep
the original normalization
$Z_N=k_1/(a_N\Lambda_N)$ and $x_N$ of Product.
Then for each $\epsilon>0$, for every sufficiently
large selected $d$ and then $N\ge N_0(d)$,
$$
    \boxed{\displaystyle
       \left|\frac{Z_N}{\beta_N(U_*)}\right|
              \le C_{\epsilon,q,d}\,x_N^{-1/6+\epsilon}.}          \tag{1}
$$
The statement uses the original sites and
measurements, with no extra elementary source
in this test. It also holds for the other
chirality with its reflected detector.

Take the one-letter measurement
$Y_q=A(B-\omega_\infty(B))$ of Window (3)–(4).
The letter has positive chirality. With the
charge matrix $C$, clover $F$, half-overlap
$D$ and centered substitution $B_{s,N}$
including waves, the deletion at this letter
in field order is
$$
       \frac{2Z_N}{h_Nt_N}\,
          B_{s,N}P_+(1-D)C^{-1}
                   \big(\gamma(F)P_+\big)^T f_A^{(q)} .           \tag{2}
$$
The other factors of the measurement, including
its clover, indicators and normalization, remain.
Indeed in Deletion (1) only the term with the
output source occurs. The transpose to its
output column gives one minus sign since
$((1-D)C^{-1})^T=-(1-D)C^{-1}$ by skewness
of $C,CD$. The field-order conversion at
two odd letters gives a second minus by
Contact (1). The left $P_+$ commutes through
the spin-blind substitution. This calculation
is on the entire occupied ket. There is no
inverse Dirac operator in (2).

We first justify the local constant test
in Tree (1). On the support of $g^{(q)}$
in $A$ the specified component of $f_A^{(q)}$
is one in the chosen chart with a margin
$\delta a_q$ for a fixed $\delta>0$.
Each step with incoming level $l$ has
displacement at most $2(J_l-1)a_{l-1}$
in the lifted path by Transport §3. Since
$J_l\le J_s+l-s$ and all ratios are at
least three, the sum of these displacements
is at most
$$
       2a_s\sum_{\substack{n\ge0\\\mathrm{successive\ steps}}}
                         (J_s+n)3^{-n}
             =a_s(3J_s+3/2).
$$
By Window (2) and delay this is below
$\delta a_q/2$ for large $q$. Choose $q$
this large and keep it fixed in Rank and
Scalar. The first and last spin slots of
the desired matrix are now on one trivialization
along **every** such path.

For a chain in the expansion of $D$, transport
the test spin at its far end back to the
near end by just the spin transition of the
lift. Equivalently in the calculation with a
matrix replace the test by that constant slot
on each lifted chain. This convention also
defines a periodic matrix for roots outside
the support of $A$. The matrix uses the
periodized signed kernels with a second
spin transition on the lifted test. One
can assign each fixed-range block of Rotation
§2 its lift before concatenating, since the
side exceeds twice its range. Consequently
no cancellation within the block has been
lost. The full calculation at the measured
site agrees on all chains of displacement
less than $\delta a_q/(2a_N)$. The error
is at most $C_{q,d}\exp(-c_q/a_N)$ in
the scalar integral, with the prefactor
in (2) included. Indeed the block length
must exceed $c'_q/a_N$. Use the uniform
exponential tail of Breaking, Lemma 1,
and Variation (1) with no insertions.
The absolute row cost of $B_{s,N}$ is at
most
$$
         M_{s,N}^{3/2}
              \exp\left(\tfrac12\sum_{\substack{s\le l<N\\
                                      \mathrm{steps}}}|z_l|\right),
         \qquad M_{s,N}=a_s/a_N ,
$$
by the path probabilities. This grows at
most as a fixed power of $M_{s,N}$ by
Regular (1) and $L_l\ge3$. Modulus (3)
bounds the other growing factor by
$C\sqrt{\beta_N/a_N}$. All remaining
measurement coefficients are bounded at
fixed $q,d$ by Window. Decrease the tail
rate. This proves the claimed error at the
original observable, even for winding chains.


## 2. The decay estimate

With the matrix convention of §1 the raw input
is Tree (1), in the channel and norm of Transfer.
The starred input cost is at most $C_{J_N}$
by Breaking, Lemma 1. In detail one clover
costs $t_N$ on a protected chart, also upon
positive normalized differentiation. The
other factors have summable block lengths
and the raw failure uses the startup value
estimate. The chains are cut on the actual
block supports. No good mask has been added
to the physical half-overlap.

At fixed links compose (2) down to level
$s$ with that one passive slot. On each
step the extra factor in Transfer is
$L_{l+1}^{1/2}$, so removing it on the
whole interval gives $M_{s,N}^{-1/2}$.
Everything in the square brackets below
is a marked exponent increment evaluated
on the full integrated output. For the
scalar reading $L(f_A^{(q)};Y_q)$ of Deletion
(1)–(2) this yields
$$
 \begin{aligned}
 |L(f_A^{(q)};Y_q)|
 &\le C_{q,d}\frac{Z_N}{h_Nt_N}
             M_{s,N}^{-1/2}
      \left[\left\|T_s\cdots T_{N-1}G_N\right\|_{*,s}\right]
              +C_{q,d}e^{-c_q/a_N} \\
 &\le C_{\epsilon,q,d}\sqrt{\beta_N}\,
           x_N^{-2/3+\epsilon}+C_{q,d}e^{-c_q/a_N}
  \le C'_{\epsilon,q,d}x_N^{-1/6+\epsilon} .                        \tag{3}
 \end{aligned}
$$
For the first line use the unmarked absolute
packing norm of Variation §4 at the fixed
level $s$ after integrating the finer steps.
One increment at that level costs a bounded
multiple of its norm by rooting that packing
at the one occurrence. The finite volume
in sites, $t_s$, the norms of the retained
tests and the complete exterior evaluation
are fixed costs. The scalar ratio
$e^{u_s}/\mathcal Z$ is bounded by Common
(3) and the finitely many steps between
zero and $s$. This uses a signed integration
**before** taking the last norm on the
marked coefficient. The no-insertion
absolute history bound in §1 was used
only for the exponentially small chain tail.
For the second line use Product (3) with
a smaller loss, absorbing $C_{J_N}$ by
delay, and Modulus (3) with
$a_N M_{s,N}=a_s$. Finally $\beta_N\le2x_N$.

By Scalar (4), with this very choice of
$q$ and both limits taken successively,
$$
     \lim_d\lim_N\frac{\beta_N(U_*)}{Z_N}
                 L(f_A^{(q)};Y_q)=m_A(U_*)\ne0 .
$$
The modulus at finite cutoff thus exceeds
$|m_A(U_*)|/2$ after the successive thresholds.
Division of (3) by that finite modulus proves
(1). No lower bound at a varying detector
resolution has been used.

## 3. The two equations and the six parts

Use the single original insertion and the
whole retained output of Scalar, including
the elementary blocks and measurements in
that statement. For additional arbitrary
physical positions use exactly the incident
prescription $\mathcal B_N$ of Products
(3), (5), (8)–(10), in its specified order
of limits and on the same diagonal.
With $I$ the list of other physical positions,
write $T$ for its given product prescription,
$J$ for the limiting current, $J^\flat$ for
its gamma trace projection and $\ell^i$ for
Weights (2) in the six-part order of Deletion.
The following entries have the common
elementary factor $\mathfrak m_{J_{\rm meas}}$
of Products (2).

| One distinguished original row | Limit with the common factor suppressed |
| --- | --- |
| $Z_N\mathcal E_1(f)$ | $0$ |
| $Z_N\mathcal E_2(f)$ | $T(J(\partial f),I)$ |
| $Z_N b_i(f)$ | $-\ell^i T(J^\flat(\partial f),I)$ |
| $Z_N(\mathcal E_1-\mathcal E_2)(f)$ | $-T(J(\partial f),I)$ |

Indeed in (1) take any $0<\epsilon<1/6$.
All four scalar multipliers of Scalar §2
have zero inner limit, since $q_N\to1$
and $e_N^i\to0$ by Coefficients (2).
For $I$ empty the estimate holds in total
variation **before** any choice of a bounded
measured test. At fixed retained level $t$
and selected period $d$, take the four original
measures in table order and subtract the four
finite measures of Scalar (6), respectively.
For each difference,
$$
  \|\text{difference}\|_{\rm TV}
                 \le C_{\epsilon,q,t,d}x_N^{-1/6+\epsilon}.              \tag{4}
$$
Indeed (3) of Scalar bounds the norm
of $\beta_N(U_*)L/Z_N$ by a constant
at these fixed levels by convergence of its
two factors. Each multiplier is bounded by
a fixed multiple of (1), uniformly in the six
indices. The errors in Scalar (7) have this
bound too since $\beta_N\ge x_N/2$ and
$x_N$ is affine in $\log(a_0/a_N)$.
This is a rate relative to the **moving**
current measures. Their convergence on the
fixed graph, followed by the local period tests,
gives the stated limits without a rate for the
currents themselves. In particular
this applies to the original rows on the
whole output, without changing the test
by a counterterm at a measured position.
For arbitrary $I$ multiply the first
convergent row of Products (2) by (1)
**in its completed expression**, then
use the second row and the bounded inverse
$q_N^{-1}$ in (8). The middle line of (9)
there is its estimated residual on unrestricted
tests. Its last line tends to zero by the
same argument. The first line gives the
third entry by the original current limits.
Formula (10) gives the final sign. The
common current derivative is the positive
one. The finite sum identity Products (11)
is unchanged.

## 4. Keeping the retained contacts

There is a second way of obtaining §3 on
the same hierarchy. It keeps the original
gluino equation **without** a change incident
on a retained polynomial. Use the common levels
of Products §1. In particular its batch index
$q$ is independent of the fixed detector in (1).
For each original row $R$ of the table, use
the following finite $P$ on the positive central
test derivative, in table order,
$$
       0,\qquad q_N^{-1}J_N,\qquad
       P_i+(e_N^i/q_N)J_N,\qquad -q_N^{-1}J_N .
$$
Here $P_i$ is the first current of Deletion §2.
Take just
$$
   \boxed{\displaystyle
      \mathsf T_N(P,I)+\nu(R,I)-\nu(P,I).}                           \tag{5}
$$
In this formula $\nu$ uses the original equation
or breaking at $N$ with the other polynomial
positions at $t$, with their entire prescription.
For $\mathsf T_N$ take the integrated current
prescription of Products §1. Its central derivative
is applied in the order specified there.

Indeed the last two terms of (5) are bounded
by the right side of (4) with a constant also
depending on $I$. For tensor tests apply each
ordered operation on the retained output to (4),
using the last paragraph of Deletion, with no
separation in the physical tests. For joint
profiles one needs the estimate on a finite
test seminorm. At fixed $t,d$ the family of
measures on the right of Scalar (3) after
tensoring is bounded on each smooth profile
by its convergence on the fixed graph. The same
uniform bound on the moving graph follows
from the unmeasured output bound there and
the uniform variation of the elementary factor.
On profiles supported in a fixed compact
chart the uniform boundedness principle gives
a bound by a finite smooth seminorm. Equivalently
apply it to the scalar tests of norm one in
the duals of the output spaces, whose union
is pointwise bounded. The other errors have
finite seminorm bounds in Deletion. Thus the
absolutely summable profile expansion of
Deletion applies after increasing its order.
This proves the assertion, also with retained
output operations at the earlier fixed $s$.
As usual use the cutoff limit first. A common
diagonal may include this error after fixing
$t$ on each of its finite demands. This
requires no bound uniform in $t$.

Thus the **only** additions in (5) are those
of the current difference
$\mathsf T_N(P,I)-\nu(P,I)$. They are incident
by Products (3) and its proof, applied linearly
to the current components. At empty $I$ the
difference is zero. At all $I$ the last entry
is the first minus the second. Moreover
the sum of the six comparison currents minus
the last comparison current equals
$r_N J_N^\sharp$ by Deletion (5), with the
same finite coefficient and gamma trace
complement. The same linear combination of
the differences $\nu(R,I)-\nu(P,I)$ vanishes
exactly by that identity. Consequently (5)
has the same finite sum (11) of Products,
including every numerical subtraction and
the original permutation of the odd sources.

One must specify which equation contact is
meant. On common physical tests, with **no**
auxiliary observation, subtract the limiting
Ward prescription (3), (11)
from the limit of (5), in the order of this
table. The differences for the two equations
are **both**
$\mathfrak m_{J_{\rm meas}}\otimes T(J(\partial f),I)$,
and those for the six parts and the variation
are zero. The common difference has support on
the physical incidences by the local current
Ward identity. It cannot be discarded in a
comparison of separate equations on joint tests.
This comparison uses the intersection of the
two measured families. It makes no assertion
of vanishing on an arbitrary auxiliary history.

These are limits of one distinguished row.
An incident correction at another physical
position has not been shown to vanish by this
argument. In particular it does not remove
the bare direct hits on physical mass tests
or give estimates for several simultaneous
unmodified breakings. No statement about
a shrinking Dirac spectral window or a
physical Hamiltonian gap is used or inferred.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
