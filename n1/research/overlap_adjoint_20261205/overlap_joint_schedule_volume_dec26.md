# A single four-space limit of the measured and renormalized coefficients

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D04.2, D07.2 and D10.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 26 December 2026 UTC.
Input main **79fbd58a98704d0e04189e772203e37ee72efb4e**.

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
Use the fixed-period result with its cited
November hypotheses. The volume estimate on
the physical density is the four-axis estimate
Limits (8), obtained after taking the cutoff
limit at fixed period.

* [Fixed limit §§1–5](overlap_joint_schedule_limits_dec26.md)
  **61cffc261002b5877ff8a6035100c614e8fbff8b**.
* [Sewing (1)–(4)](overlap_joint_schedule_sewing_dec26.md)
  **599d8226d8e7f5990d673531c3631825515b9c8b**.
* [Contacts §§1–3](overlap_joint_schedule_contacts_dec26.md)
  **24bc7c181e95df09246f538a18e4f703027665f6**.
* [Table §§1–4](overlap_joint_schedule_table_dec26.md)
  **e740066ac9bbe1c41b68ec70286c9397fefc5486**.
* [Common (1)–(3)](overlap_schedule_common_dec26.md)
  **c07cdcd69795530093b3566ba10ce8640ca61923**.
* [Limits (1), (8)–(11)](overlap_schedule_limits_dec26.md)
  **6cb1cb6755310124994ad9b99596bf95b2c66336**.
* [Reflection §5](overlap_schedule_reflection_dec26.md)
  **beb174559c379ad9e4ffc9b8e89671e49aeee1ba**.
* [Translations §§2–4](overlap_schedule_translations_dec26.md)
  **5f988c639db34254db83b538ce41e709b3d2a66e**.
* [Derivatives §4](overlap_schedule_derivatives_dec26.md)
  **fbdcb76d2c635202ced943ba9b9ca62f88abf29e**.
* [Family (3)–(4)](overlap_mixed_family_dec25.md)
  **5f0685ba0bccbb970885783c60819db6a08d3579**.
* [Tags §§1–4](overlap_antiperiodic_tags_dec25.md)
  **fdafd97543cebdd16c0a437fedc72612c0d62d51**.
* [Forest (1)–(3)](overlap_division_forest_dec25.md)
  **9417225582a158e7f1eb2ebd5f8e1df18fb2499b**.
* [Expanding §1](overlap_mixed_expanding_dec25.md)
  **b94e7cdd3daca0583b8e50e49361dd81709a7269**.
* [Saturation §§1–2](overlap_mixed_saturation_dec25.md)
  **1972710290d70692250ab243de52412510168aec**.
* [Spin declaration §§2–3](../../milestones/overlap_spin_1_12.md)
  **9e1dfdac39a5b1a1a4a06d1c171c24ad33790848**.

## 1. Uniform local data

Use the single subsequence of Fixed limit on
every selected period $d=3^i$. The mass is
zero at each cutoff. The inverse coupling
$x_*$ in the original physical reading and
the original length are fixed in Common (1).
The reference of each renormalized label
is a fixed multiple of that length.

Let $K$ be a compact cube on the lift. Use all
the data of Fixed limit §1 local to $K$, with
a fixed bound $u_{\max}$ on the measured widths.
Include whole cells used by noisy fields, every
path, stencil, profile and coefficient argument,
and the two ends of each link. Enlarge the cube
by a fixed amount for the cells meeting the
supports, for the scalar translation cell and
for the finite-level auxiliary dependencies of
Reflection §5. All used measured grids have
their common origin. Use the same collection
of shrinking widths as functions of cutoff
for all periods.

For sufficiently large selected $d$ each
fixed width divides the period and $d$ exceeds
$32u_{\max}$. The enlarged cube is in an
ordinary lift with the required margins.
Move the four seams outside it by changes of
spin sign with determinant one on the twelve
components per site. The link fields are
periodic, the overlap is conjugated and the
endpoint signs on products transform with
their slots. Thus no new character or
normalization is introduced. Take the
auxiliary tests on finitely many levels
$l\le s$ supported on these lifted arguments.
Their fixed neighborhood on the lift is
independent of $d$ once it fits. One can
choose a single larger cell of Limits §3
with the required margins from its faces.
This choice for an estimate places no
restriction on collisions within the
word.

Use the row costs of Fixed limit §5.
The number of spin-color coordinates meeting
a box of side $R$ at fixed width $u$ is
at most $12(2+R/u)^4$, with the count of
cells interpreted as in Expanding §1. For
a unit bounded physical profile at one
width its first squared cost in Family (3)
is at most $(R+2u)^4$ and the second adds
a factor $u$. This includes the unblocked
width. For fixed discrete gauge observations
use only the required finite local graph,
forgetting all other variables. A test of
the full growing torus without fixed local
support is outside this assertion.

## 2. The measured factor

Write $\mathfrak m_I$ for the measure of
Fixed limit §3 at period $d$, with $b$ unit
elementary tags and $g$ gauge averages. As
in Tags (2) there are constants $C_K,C_K'$
depending also on the prescribed stencil and
path bounds and $u_{\max}$ such that
$$
       \|\mathfrak m_I\|_{\rm TV}
          \le b!\,(1+C_K)^g(1+C_K')^b A_1 ,
             \qquad
       \mathfrak m_I=0\quad\text{for odd }b.                        \tag{1}
$$
Here $A_1$ is the absolute series in Forest
(2) at radius one. Indeed split into the
tree and other blocks of Table. The tree
block on $k$ labels is bounded in rotation
mean by $(C\sqrt{1+k})^k\le k! A_1$ for
the two unit budgets. The proof is on full
rotations in the actual cells, and projection
to a subgraph can only decrease variation.
Each other entry is bounded by a fixed
support integral times the numerical column
bounds of Table, including all coincident
cases. There is no surviving cross block with
the tree. The pairing count is at most
$(b-k)!$. Apply $k!(b-k)!\le b!$ and the
profile sum bound per gauge average. This
proves (1) first on finite lists and hence
also in the row completions by truncation.

In the fixed graph all connector products
use only cells meeting the stated supports.
The joint law in Fixed limit §3 places product
Haar on the distinct subintervals, with the
single shared product at every occurrence.
Its local marginal is independent of the
period. The entries $G_{ij}$ are infinite-grid
means. The width ratios in the shrinking
contacts are independent of $d$ since the
cutoff sequence is common. The only remaining
period choices are the bounded expectations
on the shrinking stencils and the finite
offset choices at equality of a polygon and
grid coordinate. Select on the countably
many shrinking sequences and stencil radii
by weak compactness on finite products of
the group, and on the countable grid
coordinates by the finite choices. Use
the volume subsequence of Limits §4 and
Translations §3, refined by this diagonal.
This does not change the limits already
obtained there.

Thus $\mathfrak m_I$ converges in variation
on the local measured graph. At stabilized
incidence all discrete operations act on the
same Haar law. The scalar expectations have
converged and no other coefficient changes.
For the row completions use (1) on the
discarded tails first, independently of $d$.
Write $\mathfrak m_{I,\infty}$ for this limit.

## 3. The joint functional

Let $\mathcal O$ denote a product of $p$
physical labels of dimension at most $\Delta$
in the prescription of Fixed limit. For
$p=0$ take $\Delta=0$. Use the norms
$$
 D=\max(5,4+\lceil p\max(\Delta-4,0)\rceil),
       \qquad m=D+1+\lceil\Delta\rceil
$$
and unit physical vectors with profiles $f_i$.
As in Tags §§2–3 expand measured rows at
fixed widths in their deterministic coordinates,
putting the row costs in the coefficient array
$Y_I$. Keep every shrinking or unblocked
smooth row whole. The array is bounded and
Borel in the measured arguments $W_0$ and
the auxiliary arguments $A$, with values
in finite linear combinations of products of
auxiliary slots. Denote by $\|Y_I\|_*$ the
infimum over such representations of the sum
of products of supremum bounds on coefficients
and row norms in their own cell units. Include
the factors $a_l^{-3/2}$ of field units when
used. Write $\omega_d$ for the cutoff limit
at this period, and $\omega_d^{\rm aux}$ for
its restriction to the physical and auxiliary
arguments. With the order signs of Fixed
limit §4, for the whole word $T$ we have
$$
 \begin{split}
 \omega_d(T)
   &=\sum_{\substack{I\\\mathrm{coordinate\ lists}}}\!\!\pm
      \int\mathfrak m_I(dW_0)\,
        \omega_d^{\rm aux}\big(\mathcal O\,Y_I(W_0,\cdot)\big),\\
 |\omega_d(T)|
   &\le C\,b!\,(1+C_K)^g(1+C_K')^b A_1
       \left(\sum_{\substack{I\\\mathrm{coordinate\ lists}}}
                       \|Y_I\|_*\right)
       \prod_{\substack{1\le i\le p\\\mathrm{physical\ labels}}}
                         \|f_i\|_{C^m}.
 \end{split}                                                        \tag{2}
$$
The constant $C$ can depend on $K,s,p,\Delta$
and the fixed prescription bounds and margins
used for the enclosing cell. It is independent
of $d$. The first identity is Fixed limit (1).

For the second, at fixed $W_0$ transfer **all**
reads below $s$ on one history to $s$. Use
the alternating evaluation on the rows of
$B_{l,s}$, and then average over the actual
draws below $s$. By contraction the resulting
operator norm is bounded by $\|Y_I\|_*$. The
fixed read enlargement of Reflection §5 fits
in the larger cell of §1. Color contraction
may initially involve $W_0$. At fixed $W_0$
the auxiliary density with the physical labels
alone is gauge equivariant. Thus replace the
whole auxiliary observation by its average
under site rotations at $s$, of no greater
norm. This step uses the product in the
**limit** formula of Fixed limit, with
$W_0$ now a parameter. Split by parity
and retain the even total. Apply Limits (8)
at one group in the cell. Its $L^1$ cost is
bounded by the supremum since the reference
law is a probability. For physical derivatives
use Derivatives §4. The correction of
Translations (5)–(7) uses only finitely
many partitions with each label occurring
once and with the enlarged translation cell.
Its own coefficient bounds are independent
of the period at this stage. This proves
the asserted auxiliary bound including the
correction. Apply (1) to conclude (2).

Every fixed $W_0$ gives an allowed test of
the auxiliary functional. The limit in
Limits (9) holds for all such tests on one
sequence by separability in the local $L^1$
norm, with the simultaneous transformations
of the finitely many actual levels there.
In particular the finite laws on lifted
instruction sets stabilize as described in
Limits §4 and the bounded substitution kernels
converge on the fixed tests by dominated
convergence in the common arguments.
The scalar correction has limit Translations
(7) on the same sequence. At fixed period
the integrand is measurable in $W_0$ by
the fixed-level density and Fubini. Its
limit is measurable by pointwise convergence.
First replace $\mathfrak m_I$ by
$\mathfrak m_{I,\infty}$ with the uniform
auxiliary bound and convergence in variation.
Then use dominated convergence under this
fixed finite variation. Consequently
$$
 \boxed{\displaystyle
 \lim_{d\to\infty}\lim_{N\to\infty}\omega_{d,N}(T)
  =\sum_{\substack{I\\\mathrm{coordinate\ lists}}}\!\!\pm
       \int\mathfrak m_{I,\infty}(dW_0)\,
           \omega_\infty^{\rm aux}
                 \big(\mathcal O\,Y_I(W_0,\cdot)\big).}             \tag{3}
$$
Both limits are on the indicated subsequences.
Use the full finite experiment of Fixed limit
for $\omega_{d,N}$. No extraction depends on
$Y_I$, and no assertion of variation convergence
in the changing global auxiliary space is
needed. The uniform bound (2) passes to (3)
and justifies the row completions by telescoping.
The finite identities of Fixed limit §4 pass
on every overlap.

## 4. Joint position tests and sectors

Let $q\ge1$ be the number of continuous positions,
including the $p$ physical profiles when used.
On fixed product charts take a smooth compactly
supported joint profile $\Phi$, allowing Borel
dependence on the fixed gauge arguments and
uniform bounds on position derivatives. A
sufficient joint seminorm in those charts is
$$
        \sup_{W_0,A}\|\Phi(W_0,A;\cdot)\|_{C^r},
             \qquad r=(m+4)q+2 .                                   \tag{4}
$$
In fact use a larger box with compact
single-position cutoffs equal to one on
the support. Expand only in the position
coordinates. Integration by parts in a
largest frequency component at
$n\in\mathbb Z^{4q}$ bounds the uniform
coefficient by $C(1+|n|)^{-r}$ times
(4), using the direct integral at zero.
The product cost of the modes is at most
$C(1+|n|)^{mq}$ since this order dominates
all separate profile bounds, including
within-cell Lipschitz norms. Transfer
the spin signs on lifted charts before
expanding. Thus the majorant is summable
by
$$
       \sum_{\substack{n\in\mathbb Z^{4q}\\
                        \mathrm{Fourier\ frequencies}}}
                    (1+|n|)^{-4q-2}<\infty .
$$
Use Fixed limit §5 on the cutoff tail at
fixed period and (2) for the cutoff limits
as the period grows. Each finite sum
converges by (3) and the tails tend to zero
uniformly at the respective stages. At
fixed cutoff the same expansion reproduces
every contact jet since the derivatives
used are within the separate orders.
Partitions inside the charts give agreement
on overlapping supports. Products whose
supports must stay in an open half space
can use cutoffs and finite product boxes
inside it. Borel scalar factors and finite
coordinate expansions use the same bound.
For pure physical labels $q=p$ the order
is exactly that of Limits §1.

These results use all admitted components
of the original gauge law. In particular
the compulsory top forms of Contacts §1
are taken before every estimate on the
original integral, with no sector-dependent
denominator. For the unmarked elementary
and auxiliary words one can also keep a
fixed index indicator as in Saturation §2.
Indeed Contacts (4) is an integral of
norms so it allows that indicator. In the
leading $\widehat Z T$ all elementary
contacts are numerical on the output.
By Saturation (3) the indicator there
equals the projection on centered output
monomials whose number of plus slots minus
minus slots is the indicated index. Every
remaining substitution preserves that
difference. Take the contraction after
Sewing and on the selected ordered output
slots, before any auxiliary evaluation.
For finitely many local output slots this
is a finite decomposition of their tests,
so the same bound and both limits apply.
With higher renormalized marks (3) is the
**total** coefficient including every
saturation. We have not commuted an index
projection through their mixing maps.

The vacuum and physical trajectory here
have the trivial center background of Spin
declaration §2. External center response
is a separate question there. No change
of character, interchange with a volume-first
limit, comparison of all regulator sequences
or separate mass limit occurs in (3).

Signed by OpenAI Codex GPT-6 /root under Li Botao.
