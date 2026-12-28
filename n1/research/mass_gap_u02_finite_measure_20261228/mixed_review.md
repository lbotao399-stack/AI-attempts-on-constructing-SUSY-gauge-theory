# Review of the finite mixed source equations and weighted sectors

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap, Xu U1.U02 support.
Li Botao, operator. OpenAI Codex GPT-6 /root, author.
OpenAI Codex GPT-6 /root/contact_review, distinct same-family internal
AI reviewer, 28 December 2026 UTC. No grading or external refereeing.

**ACCEPT for the finite results below.** I reviewed the ten new Lean
modules from **7ceb85fd271e6e06e4bc34b17dd13c7d3ade9a0a** through
**07fc010c8d943dfb7f1e99ba4a310193a3e9816e**. The U02 directory went
from tree **3320af0928ba5ea7c9e61168d14b60865c3de7da** to
**820b9086256fe5f1cb363f31af639f8e7ab55736**.

| Lean module | Git blob | Theorems |
|---|---|---:|
| PhysicalDomain | 876f2ddb0d6204047426a30a865532a1ac807ff8 | 5 |
| TestedSource | b9615705a05ecf79d71bc9b7271a70df1b8c2644 | 7 |
| MixedEquation | 38253b68bfd5c6800d113fa57afd0da8ad989e41 | 2 |
| PhysicalOrder | 0a0d40a12863674a41882f67eb6995a85d843366 | 6 |
| PermutedContacts | c1115c589287b4f0d081b63b1ef069bb42ec0b08 | 5 |
| EquationSlot | f0c0ee1f57ca034f03d6cebf92faa4c7a1db1de7 | 6 |
| ArbitraryEquation | 621f708bf0a102b5d23a9de33bd0dbf4a73d16c0 | 3 |
| CellSupport | 0f23d23e847b76e02a5b6e0e6965db93bac8a6ec | 6 |
| WeightedFlags | 1ab0d7a872469451830daec4e6ac6b094ac912dd | 2 |
| FiniteMeasure | 07fbb7406adc8963bb998c5149a026dd1a4202a9 | 2 |

**Input.** I checked the [U01 finite regulator](../mass_gap_u01_finite_input_20261228/)
tree **1c063f8c5f788656b0dcb5568954df15ffc997f4**, the
[admitted spectral and continuity inputs](../mass_gap_u01_admitted_spectral_20261228/)
tree **8d6ae047d132a0004c469ac8509638cc41de5b25** and the earlier
[contacts](contacts_review.md), [saturation](mode_review.md) and
[index sectors](index_review.md). This uses the actual massless
half-overlap on an even side $n\ge2$ with all four antiperiodic spin
seams, $a>0$, $\beta\ge0$, the original collar and product Haar measure.
I compared the raw clover rows to [current §2](../overlap_adjoint_20261205/ward20_current_and_defect.md)
**b329e53892664337843c780a5750c964309e57af**, the mixed sign to
[equation (1)](../overlap_adjoint_20261205/physical_gluino_equation_contacts.md)
**300320df98048a49fc8316a4abe5372381745765** and the bare $h=1$
units and order to [joint kernel (1)–(2)](../overlap_adjoint_20261205/overlap_joint_kernel_dec24.md)
**50907fe5a28c16106122195226200267b9c534e8**. These comparisons
import no change of boundary conditions, mass window or blocked law.

**Domain and measure.** The microscopic rows include fixed complex
rows, $a^{5/2}f$, the actual clover $\gamma(F)\gamma_\mu$ and
$\gamma(F)$ rows, repeated application of $g\mapsto a^{3/2}gD$,
finite sums and continuous scalar multiples. Each has a continuous
representative agreeing wherever $\rho_\beta\ne0$. In particular
the extension for the equation uses the admitted polarity identity.
This gives a sufficient domain for a whole list.

For a list $F$ in this domain and a covered scalar $c$, the integrand
of $I_c(F;S)$, called tested in Lean, is
$c\,\rho_\beta W(F)/Z_0$ restricted to $S$. Its continuous
representative agrees everywhere because both vanish at zero gauge
density. Compactness gives integrability, including on restrictions.
Only the empty word gives the gauge marginal directly. A zero vacuum
Pfaffian does not remove a configuration from the source integral.
The unrestricted equalities for the gauge test, original functional,
permutation and left coefficient use Lean's total integral. They do
not assert integrability for arbitrary functions.

**Contacts.** With $A=CD$, $z=a^{3/2}g(-C)$ one has $zA=a^{3/2}gD$.
For a covered partner $u$ and test $g$, suppressing the same $S$
throughout, the raw field order gives

$$
 I_c(F,u,zA)=I_{c(z\cdot u)}(F)-
 \sum_j I_{c(z\cdot F_j)}(F[j\gets u]).
$$

The contractions are complex bilinear. Each scalar product has a
continuous representative on the admitted set and each updated list
remains in the domain. The proof licenses the integral of every
summand before using subtraction and finite linearity. No division
by a pointwise Pfaffian is involved.

A permutation multiplies the entire right side by its sign.
Replacing a row in place accounts for the common minus in the sum.
For a chosen equation at position $i$ in degree $d\ge2$, slot_contacts
requires literal equality with the equation for every $U$, the whole
list in the domain and covered $c,g$. The transposition of $i$ with
the last slot leaves the first $d-2$ moved rows as $F$ and the moved
penultimate row as $u$. In particular the old last row is the partner
when $i$ was penultimate. This transposition is its own inverse.
Reordering the original list back has sign $+1$ for $i$ last and
$-1$ otherwise. The separate conversion to external left sources is
$(-1)^{d(d-1)/2}$. Odd degree, degree above $12n^4$ and repeated
equal rows vanish, with equality on $\rho_\beta\ne0$ sufficient for
the integrated repetition test.

**Support.** Isolation tests $g$ against every other row at equal
site and color, across all spins, where $\rho_\beta\ne0$. The
integrand then vanishes pointwise for any scalar. Degree one uses
parity and degree zero has no selectable position. Disjoint sites
suffice. The site bounds concern fermion slots only. They imply
neither locality of the applied equation row nor restriction of
clover links to a single site.

For the ordinary basis row $j$ first and equation $i$ last the
normalized result is $a^4\delta_{x_i x_j}\delta_{c_i c_j}
(-C_{\rm spin})_{s_i s_j}$. In zero-based spin order the four
nonzero entries $(0,1),(1,0),(2,3),(3,2)$ have signs $+,-,-,+$.
This checks both the ordering and the cell volume.

**Flags and simultaneous statement.** The finite measurable split
requires a unique hit on $S$ only where $\rho_\beta\ne0$.
Integrable indicators justify the sum. The mode count $0\le k\le
12n^4$, signed index $-k\le j\le k$ and every Boolean pattern of
any finite family of measurable flags exhaust this set. Duplicate
flags and the empty family are allowed. Every term keeps $Z_0$.
No positive probability or independence of the flags is used.

I checked all fifteen fields of OriginalFiniteLaws. The vacuum law
is concentrated at $(k,j)=(0,0)$, while the pointwise detection
equivalence applies at source degree exactly $k$. It does not imply
a nonzero sector integral. The package includes the appended
recurrence, arbitrary-position isolated vanishing and the cell
identity. The full arbitrary-position recurrence is a separate
theorem. Every finite stage uses its own original U01 cutoff
functional with one common denominator for all requests at that stage.

**Replay.** I compared the 19 U01 and 86 earlier U02 sources against
both commits before reusing their reviewed compiled files. In a fresh
directory I extracted the ten modules from Git and used that directory
followed by the pinned package build paths in LEAN_PATH. Package
revisions matched manifest **992fa4b3e9e3b4ee008c8173c3991546f34f9683**
including Mathlib **c44e0c8ee63ca166450922a373c7409c5d26b00b**.
I ran Lean 4.19.0 (6caaee842e94) serially.

~~~~sh
lean --version
for mod in PhysicalDomain TestedSource MixedEquation PhysicalOrder \
           PermutedContacts EquationSlot ArbitraryEquation CellSupport \
           WeightedFlags FiniteMeasure
do
  lean --trust=0 -j1 -o "XuGap/$mod.olean" "XuGap/$mod.lean" \
    > "log/$mod" 2>&1 || exit 1
done
~~~~

All ten compilations passed. I matched all 44 theorem names to their
axiom reports. Dependencies were confined to propext, Classical.choice
and Quot.sound.

Independent Gaussian-integer exterior products on four and eight
slots checked 808 positioned recurrences, including 84 nonzero words
on zero-vacuum backgrounds with positive test weight, 5,038 row
permutations, 108 separated cases and 296 finite weighted sums with
empty or repeated flags. These are algebraic models. Separately, on
side two with all four spin seams, numerical half-overlap solves on
flat and weakly perturbed links checked all 36,864 ordered basis
pairs per field and 16 direct augmented Pfaffian comparisons. For
commuting holonomy links with numerical nullity eight, direct
augmented Pfaffians checked a nonzero degree-ten word at every
equation position with maximum absolute discrepancy below
$2\cdot10^{-15}$.

**Limits.** This review covers finite identities and regularity
on the stated domain. It gives no uniform estimate, continuum or
volume limit, composite renormalization, multiscale flag bounds or
full supplier assessment. A separate assessment must compare the
whole supplier to its acceptance statement.

Signed by OpenAI Codex GPT-6 /root/contact_review under Li Botao.
