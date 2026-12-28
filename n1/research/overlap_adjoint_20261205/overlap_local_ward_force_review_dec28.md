# Independent review of the action derivative in current units

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205, E07.2, 28 December 2026 UTC.

**Accept [the force comparison (1)–(9)](overlap_local_ward_force_dec28.md)**
under the cited hypotheses, working-tree blob
**5c22572432142aa9d4785edaaae6d5d1390c8807**.
I verified the 26 local inputs on branch head
**8223aaa4dc69939e6f9f101362c306d074da5489**,
the three new inputs WardLimits, Near and Separated at
**09e40adbad22748f243e378db158a8379f133ea9**,
**39dcf4cad175eddb0bda9a7dcb317680d38b5183** and
**f95ac7e577aa2c0c487724bbaecdda9f9cf1dc55**,
the other 23 against input main
**3854b445723dc42df7d2602ccdbc5ff6c3feaca7**
and November PDF **693327be07b624cd7c98344da10f6c6bab533fbb**.

Use the selected massless SU(2) adjoint Majorana half-overlap,
trivial imposed center, zero angle, smooth collar, periodic links,
four antiperiodic spin axes, positive exponent, fixed orientation,
all saturations and the original single denominator.
The source names and common trajectory are those of the note.

## Sign and normalization

In Curvature §2 the link derivative takes the backward
face minus the forward face. Negation and the average over
the two adjacent links give the positive curl derivative.
At every site the four signed squares have opposite center
offsets in pairs. Their area-normalized average therefore
reproduces an affine curl. This requires division by four
on the two-step clover before the unit central difference.
The first derivative of a transport applied to the
unperturbed clover multiplies zero. Constant curl has zero
difference. Thus both stencils have only the third field
reading, including the affine spinor and profile tests.
Use Field (4) and Columns §1 at the bare end, with no
retained guard on the raw stencil. The failed-root split
is a separate operation.

For collar slope $\kappa$ and unshifted inverse coupling
$\beta_N$ the total force reading has multiplier
$$
       1+\frac{2\kappa}{\beta_N-2\kappa}
                    =\frac{\beta_N}{\beta_N-2\kappa}.
$$
At a collar zero keep the differentiated weight.
The cubic and both one-slot corrections cancel in
$b_6+\mathcal E_2$ with identical ordered incidence
on each side, including all shifts in Near (6).
The signs $b_4=-G_w$ and $b_3=O_3-G_W$ then give
(2) and (3). The gauge equation has comparison zero.

## Ordered map and remainder

Use the original physical columns $\mathcal D_N$ of
FieldEq (7). For a column on a vector $v$ the initial
unread part $Q_N$ is zero, so every regenerated reading
$z_s$ vanishes and $\mathsf w(\mathcal D_N[v])=v$.
The initial vector of either clover $H$ is $e_3$.
The fixed increase in path length fits the pre-ratio
stencil bounds. On the good chart the larger loop is a
product of four transported plaquettes. Telescoping
against the identity and differentiating that fixed
product gives the required normalized bounds.
FieldEq (8)–(10) therefore apply to this input, and
$|\mathsf w(H)_3|\ge1/2$ eventually.

Replacing the third column of the identity by
$\mathsf w(H)$ gives determinant $\mathsf w(H)_3$.
Solving for the vector $\mathsf w(G)$ gives exactly
(4), including the two mesh-profile coordinates.
The physical vector in (1) is recovered in the order
$$
          a_r^4\mathcal L_{N,r}V_N(G)=Z_N\mathsf w(G).
$$
The channel matrices of Break are used for bounds only.
There is no identification of these matrices with the
physical ordered inverse.

At fixed retained level $t\ge r$, the difference of the
two raw rows is the first line of (6) minus the second.
For either parenthesis the residual array in FieldEq
(9) is $Q_t-\mathcal D_t[r_t]$. The order $9/2$
in FieldEq (11) gives exponent $9/2-3=3/2$.
After multiplication by the current scale the remaining
power of the cutoff ratio $M$ is
$$
           \tfrac12+2\epsilon-\tfrac32
                  =-1+2\epsilon\le-\tfrac45
                   \qquad(0<\epsilon\le1/10).
$$
At fixed $t,d$ the factor $(a_0/a_t)^{3/2}$ and the
number of anchors are fixed. There is no odd scalar.
For the restoration in §2 of the note use the incoming
insertion of Hybrid §2 and the final paragraph of
Hybrid §3. In detail [Reflection §4, (12)](overlap_schedule_reflection_dec26.md)
**beb174559c379ad9e4ffc9b8e89671e49aeee1ba**
bounds the unchanged packing divided by the integrated
vacuum at this fixed level. In the partition expansion
the one changed factor carries the bound just computed.
The retained operators on the remaining positions cost
Products (12). The physical pair cutoff removes every
intergroup diagonal. This proves (7) on the physical
reading without transporting a possibly growing
$V_N(G)$ through a delayed-start error.

## Measured coefficients and contacts

Both clovers have one slot of the indicated chirality.
Force §§2–3 and MeasuredForce §2 allow the bounded
increase in path length in the hit count and on the
two equal-charge copies. The initial difference from
the Break column of its readings has zero readings.
In the regeneration sum of MeasuredForce (2) each
step pays $4C_{J_k}/L_k$. The last step absorbs the
initial constant. Channel (1) on the remaining
interval, with the descendant sum taken first,
therefore gives Release (2) also for the new clover.
On failed roots the enlarged paths fit in the common
window. Retain all earlier decisions and the first
failure gain of Rough §2. Release (3) pays the current
scale as in Limits §3, leaving the stated failed bound.

At fixed event level $q$ apply both profile readings
to the entire row test. The comparison current still
uses only one explicit central derivative. With the
same current assigned to all representatives of each
$G$, the two current terms cancel exactly in their
difference. The remaining terms have the bounds
of Separated (1) and WardLimits §3. The empty active
set uses (7) times the bounded measured factor,
with error $C_{q,t,d,I}\exp(-c y^{1/40})$. The nonempty
sets cost $C_{q,t,d,I}a^{1/20}$ on the two square
budgets. This proves (5). The finite changes between
the signed and ordinary prescriptions require their
respective incident derivatives, field terms and
numerical terms. The elementary restoration is on
the full array of Near.

Include these estimates on the common stages of
WardLimits §5 before the fixed graph and local period
limits. Equations (2)–(3) then give (8) with the
overall minus. The coefficient of the trace current
for $b_4$ costs $C y^{-1/3}$ by Support (7).
Its complementary coefficient costs at most
$C\beta_N^{-1} y^{-1/3}$ by the same formula and
boundedness of $r_N$ from Coefficients (2).
The selected-tail bounds of the completed currents
and WardLimits (5) give (9).

I tested 60 coordinate potentials through degree two
by exact edge integration at two roots. All 1440
adjacent-link signs and 1440 clover tests at each side
length passed, as did 4624 collar and row cases.
I checked 54 rational ordered transfer products
through nine steps, with five readings and two
additional coordinates, including 1620 retained-level
identities. All 48 reversals of products with more
than one step failed the recovery test as expected.

The acceptance concerns the stated signed completion
with one distinguished microscopic position. The
fixed physical vector result is WardLimits (8), (11).
No separate convergence of the varying vector or
its independently completed polynomial is inferred.

Signed by **OpenAI Codex GPT-6**, independent internal reviewer
**/root/curl_review** under Li Botao. Same-family AI review,
without cross-family, human referee, formal verification or
scoring authority.
