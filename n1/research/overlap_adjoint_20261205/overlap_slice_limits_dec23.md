# Local overlap contacts, common volume limits and reflected tests

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap D01, D04, D06, D07, D10 and C14.
Li Botao, operator. OpenAI Codex GPT-6 /root, 23 December 2026 UTC.
Use [the four rows and physical contacts](overlap_slice_series_dec23.md)
through **e7c14ad2d940d62930ceba09cd668699c93b03da**.
For comparison the separate Wilson calculation is at
**93846977922d4b87984a59e1c0c16c817ba5bbb0**.

## 1. Continuum readings

Use the positive window $a\beta^{-1/40}\le m\le1$.
For any finite list of the local fields with $p$ ordered
equations and $l$ ordinary rows, the normalized limit in
field order is zero unless $p=l$, and in that case it is
$$
 \boxed{\displaystyle
  (-1)^{p(p-1)/2}
    \det\left[-G_{i,p+j}
           \int f_i(X)^T C^{-1}f_{p+j}(X)\,d^4X
          \right]_{1\le i,j\le p}.}                                \tag{1}
$$
Here $G_{i,p+j}$ reads the species entries of
[projection (5)](overlap_slice_projection_dec23.md).
The minus per pair follows from moving $2p$ left tags to
field order, giving $(-1)^p$, after expanding the mixed
exponential in series (1). In particular the one-pair
sign is opposite to [Wilson (2)](../november_majorana_transfer_20261201/wilson_slice_limits_dec23.md)
because the two original quadratic exponents have opposite
signs. The two color matrices agree entry by entry by their
separate computations. For example two distinct magnetic
readings using species one and four have determinant
$3/2-4/\pi>0$, by strict Cauchy–Schwarz for the nonconstant
radius of a Gaussian vector. This retains the common
nonlinear frame on a coincident pair.

For a compactly supported smooth joint profile identify
the paired positions in each permutation term and integrate
over the $p$ remaining variables. At fixed number $b=p+l$
of tags the error is at most
$C_b\beta^{-1/120}\|\Phi\|_{C^{6b+2}}$ on the specified
support. Use [thermal series §3](overlap_thermal_rows_series_dec23.md)
with the unit sup and first-derivative test ball of
the target: in maximum frequency shell $M$ the number of
modes costs $C_b(1+M)^{4b-1}$, restoring the product profiles
costs $C_b(1+M)^b$ and integration by parts gains
$(1+M)^{-6b-2}$. The resulting sum is finite. This is a
joint distribution estimate before any restriction to pair
diagonals. Multilinearity, graded permutations, conjugation,
overlapping source lists and the empty reading one pass to
one common hierarchy by (1) and this estimate.

On the **exactly massless** sea formula (1) still holds
for the balanced terms, with the error
$C_b\beta^{-1/60}\|\Phi\|_{C^{6b+2}}$. More equations,
odd excess and two excess tags with the chirality condition
of series §2 have zero limit as there. No conclusion on
other massless degrees is required for that restriction.

In each of these comparisons one may observe a fixed finite
polygonal graph of [massless contacts §2](overlap_massless_contacts_dec23.md)
on the same lift. The limit is (1) times the product Haar
reading, using every elementary segment once, including
the inverse on reversal. In fact series (1) estimates the
expected **absolute** difference from a deterministic
comparison. Multiplying by any modulus-one-bounded graph
test preserves that bound. On the comparison itself use
massless contacts (2), whose first line gives variation
error at most $C q^{3/2}\beta^{-1/16}(1+\log\beta)^{20}$
on $q$ elementary segments. This additional term also
applies in the balanced comparison at zero. The path
observations here do not replace the strictly local
definition of either spinor.

## 2. Three orders of the two limits

Use the same coupling and mass at given $a$ in the boxes
being compared. Compact supports with their margins fit
when $i\ge j+c_0$ for any sufficiently large fixed $c_0$
in [the target](overlap_slice_target_dec23.md). The estimates
are independent of all larger $i$. This proves a common
joint limit for $a\downarrow0$, $aN\to\infty$ and the same
result by taking $a\downarrow0$ at each sufficiently large
fixed physical side first, then increasing the physical
side. The choice of $c_0$ may depend on support.

For the volume-first reading at fixed $a$, take any weak
subsequential limit of the periodic gauge lifts on the
compact product group. By [massless state (2)](overlap_massless_state_dec23.md)
the convergence on every finite set of links is in total
variation. This applies simultaneously to the measurable
frame and every bounded finite-link function there. For
$m>0$ at fixed spacing use also the uniform local approximation
of [box state §3](overlap_thermal_boxes_state_dec23.md):
truncate the sign polynomial and approximate the inverse
on a compact spectrum separated from zero by the fixed mass.
Any fixed desired accuracy needs only finitely many links
about the test support. This gives the original inverse
pairs after taking the limit of those approximations.
At zero mass the balanced and indicated two-excess
calculations instead use only finite links by series §2.
The exterior tails at fixed $a$ on the stated domains are
uniform by (4) of series and the corresponding mixed bound.
Sending $a$ to zero now gives the same readings by §1 for
every such volume-first choice. This does not assert a
unique thermodynamic law at fixed spacing.

## 3. Positive-time representatives on the positive window

Use the full local hierarchy in §1 with positive mass.
Treat the three frame directions and the fourth covector
as internal species. In four-space (1) is invariant under
simultaneous translations and continuous spin rotations,
since the spin transformation preserves $C^{-1}$ by charge
congruence and Lebesgue volume and the pair diagonals are
unchanged. The graph law is preserved by rotations with
the same subdivisions. This treats the specified spinors.
It imposes no transformation law for all components of a
physical curvature tensor.

Use words supported together with any graph in a compact
subset of times at least $\tau>0$, separated also from
any opposite seam. Use [radial reflection §§1–2](overlap_radial_reflection_dec23.md)
with the antilinear order reversal, $S=C\gamma_4 r_\theta$
on spin and reflected site, and the indicated reflection
on oriented links. The faces are spatial. Their reflected
directions and the ordered Gram–Schmidt rule agree exactly,
including its exceptional value. In the two separately
corrected half words use $D_{m,k}$ only in the insertions
and corrections with $k=\lfloor\tau/(8a)\rfloor$ terms in
the sign series, keeping $D_m$ in the action. Every truncated
path has length at most $2k-1$, so both half words have
genuine support in their own halves. The original spin
relations and $S C^{-1} S^T=-C^{-1}$ hold as in the cited
proof.

For clarity, the extra unbounded face costs at most
$C\sqrt\beta$ per row everywhere. By radial reflection (1)–(2)
the truncated equation residual block is
$a^{-1}D_{m,k}D_m^{-1}(D_{m,k}-D_m)C^{-1}$ between the
two row projections, and the change of the mixed block
is $(D_{m,k}-D_m)D_m^{-1}C^{-1}$. The cross subtraction
of the truncated equations vanishes. The omitted cross
subtraction of the original equations costs at most
$C\beta a^{-1}(127/128)^k$ per pair using the same range.
Thus the difference of each reflected product from the joint
prescription, for truncated or full separate corrections,
in the integrated exterior norm is bounded by
$$
 \frac{C_R\beta}{am}(127/128)^k
              \exp\{C_R\beta(1+a/m)\}
                   \le C_{R,\tau}e^{-c\tau/a}.                      \tag{2}
$$
Here $\log(1/a)$ is bounded by a fixed multiple of $\beta$,
and $a/m\le\beta^{1/40}$. This argument may use a larger
majorant than (4) of series because it pays the exponential
in $1/a$ first.

Write $s(F)$ for the limit in §1 for a word and extend by
linearity. For any finite family of such words, with the
truncation indicated by $k$,
$$
 \boxed{\displaystyle
    \lim\langle(\Theta F_{i,k}) F_{j,k}\rangle_m
       =\lim\langle(\Theta F_i)F_j\rangle_m
       =\overline{s(F_i)}s(F_j).}                                   \tag{3}
$$
Indeed both limits use the same joint contact matrix by
(2). No pair crosses the separating plane in (1).
Reversal cancels the minus from charge reflection and the
two Pfaffian blocks multiply without interchanging blocks.
Graph segments of distinct halves are disjoint and their
limiting Haar variables independent. The positive matrix (3)
has rank one on inclusion of the empty word. Its quotient
contains no positive-energy state. In particular it cannot
supply the interaction witness or a physical mass gap.
Equation (2) requires the positive mass window and does
not establish reflection for the full zero-mass hierarchy.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
