# Inverse budget after filling every exact zero mode

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. XuGap U1.U08, U1.U09 and adjoint overlap D01.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 28 December 2026 UTC.
Input **0e9f38562594c3a9f8cc610157f296efaf240a95**.

Keep the fitted massless SU(2) adjoint Majorana half-overlap, four
antiperiodic spin axes, periodic gauge links, fixed smooth collar and
orientation, zero angle, trivial imposed center, positive exponent,
all saturations and one original signed vacuum division. Use the
almost-every-coupling and zero-energy selections of the increasing
schedule. Take the cutoff limit at fixed selected period before the
period limit. Assume the hypotheses of the cited adjoint results,
including [November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
blob **693327be07b624cd7c98344da10f6c6bab533fbb**, §§7–16 and
118–120, in particular Proposition 118.6 and Lemma 118.7, pp. 954–955.

* [Edges (1) and §1](../overlap_adjoint_20261205/overlap_window_edges_dec28.md)
  **075f21161c9518960b90aede9aac5b3ad52c527c**.
* [Saturation (1)](../overlap_adjoint_20261205/overlap_mixed_saturation_dec25.md)
  **1972710290d70692250ab243de52412510168aec**.
* [Words §§1–2](../overlap_adjoint_20261205/overlap_occupied_words_dec24.md)
  **72170af7001bbbb355ebe1409d7f09eb4df5b1f1**.
* [Corrected annihilation convention](../overlap_adjoint_20261205/overlap_occupied_words_erratum_dec28.md)
  **53e2e6e1f8998d8885494506148a3c045ac32ca4**.
* [Contacts (1)](../overlap_adjoint_20261205/overlap_joint_schedule_contacts_dec26.md)
  **24bc7c181e95df09246f538a18e4f703027665f6**.
* [Square (1) and §3](../overlap_adjoint_20261205/overlap_division_square_dec24.md)
  **d9abbdc1ba3f43b8fa719d4d302433128f12b480**.
* [Retained (1)](../overlap_adjoint_20261205/overlap_division_retained_dec24.md)
  **59e21bc5fe4d4585840a014a9160bcfbcc16b8d2**.
* [Distinct §1, mixed block](../mass_gap_d01_ultrasoft_inverse_observer_scope_dec29/D01-native-distinct-quaternion-mass-probe-moment-and-scalar-obstruction-dec28.md)
  **3ea3a46a3dd9aaa43a86d812b9eb043d5a35fb78**.
* [Borel grid](BorelHeights.lean)
  **fa9b2e779bedef7f48601351db0820220a916814**.
* [Tuple reading](TupleReading.lean)
  **2f4c3823401fdf8361b0dcc55011877f425e8689**.
* [Exact count for the original slots](KernelCount.lean)
  **7333a556edb90fd46747275d7aee268958c6df5c**.

## 1. The quantity to estimate

Work at a fixed original draw including the auxiliary history to
retained output $s$. Throughout these notes $c$ is a **singular value**,
so the Lean height for $D^*D$ is $c^2$. Use whole distinct spectral
projections $E_c$ and let $\Pi=E_0$. On the positive space put
$K=D^{-1}-1$, extending by zero to the kernel. Edges (1) gives
$$
 A_c(L,M)=L E_c K C^{-1} M^T,\qquad
 G_c(L,M)=L E_c C^{-1} M^T,\qquad
 k_c=\|K E_c\|=\sqrt{1-c^2}/c\quad(c>0).
$$
Here $C$ denotes charge conjugation, $A_c$ is used only for $c>0$
and $G_c$ also for $c=0$. All projections respect chirality and
pairing. The two-form $A_c$ is mixed in chirality. On each eigenspace
$K^*K=k_c^2$ for $c>0$. All matrix norms below are Hilbert–Schmidt
unless an operator norm is indicated. Thus $k_c$ uses operator norm.

Let $B=B_{s,N}$ be the actual retained rows. With one commuting
indeterminate $z_c$ per **distinct positive** value, replace the
centered output ket by
$$
 \mathcal V(z)=\Omega(B)\wedge
       \exp_\wedge\!\left(\sum_{c>0}z_c A_c(B,B)\right).             \tag{1}
$$
A skew matrix here means the form with entries above the diagonal.
By Edges §1 and Saturation (1), $\Omega(B)$ is the compulsory
top form on the kernel pulled back by $B$, times the positive
empty factor $p_\perp$ on the complement, with the original phase.
Write $\dim_{\mathbb C}\ker D=2r$. Degree $2r$ at $z=0$ gives this
same form even at deficient rank. For the bare source replace
$A_c$ by $A_c+G_c$ in (1). The extra kernel contact wedges to zero
against $\Omega(B)$ since it is pulled back from the same $2r$
directions. This uses the bare contact convention of Contacts (1)
on purely retained slots. The field-order phase has modulus one.

For a fixed ordered list of $2r+2m$ output rows and a multiset $M$
of $m$ positive values, the coefficient of $z^M$ is the sum of
the original projected word over all assignments to its slots
with the following histogram.

* Exactly $2r$ slots are at zero.
* Each $c>0$ has twice its multiplicity in $M$.

Indeed multiply each row by $\sum_c t_c E_c$ on the right.
Each zero slot contributes $t_0$, the compulsory form contributes
$t_0^{2r}$, and orthogonality and the charge relation in Edges (1)
replace $z_c$ by $t_c^2$. The resulting polynomial has the stated
coefficients by multilinearity. This preserves all ties, the signs
of all permutations and every repetition of a value. The estimates
below take absolute values **after** this grouping, before summing
the histograms or integrating. They therefore allow tests depending
on the whole histogram, including arbitrary bounded joint restrictions.
They do not in general bound the sum of absolute values over
assignments to individually named slots. Lower degrees or odd degrees
give zero. The case of zero slots and $r=0$ includes the vacuum.

## 2. Separating the compulsory columns

Let $\kappa=\|\Omega(B)\|$ in the exterior coefficient norm.
If $B\Pi$ has rank below $2r$, the entire polynomial is zero.
On the full-column stratum choose an orthonormal output frame
preserving chirality and paired reality with first $r$ quaternionic
lines spanning $\operatorname{ran}(B\Pi)$. This is possible because
$B$ respects both structures. Use the notation
$$
              B=\binom Hh,\qquad h\Pi=0,\qquad
 \kappa=p_\perp|\det_{\mathbb C}(H|_{\ker D})| .
$$
For $r=0$ the first matrix is empty and $\kappa=p_0$.
The only surviving entries of the exponential have both endpoints
in the $h$ rows, since the first $2r$ coordinates are already
occupied. Each coefficient norm is unchanged by the rotation
on the output. In particular the coefficient of a fixed physical
list can be bounded by that exterior norm times the product of its
output coefficient lengths, even if the list is chosen on this draw.

Use $P$ and $P_s$ in the signed **source** convention of Square and
Retained. For any chiral list $I$ of extra line representatives,
$P_s(I)$ is the sum over all complete output line subsets with
$I$ also taken in complete pairs. These nonnegative sums are invariant
under the above changes of output frame. Indeed the sum inserts
the exterior exponential of the sum of the output pairs, each
multiplied by its chirality sign. The alternating matrix of this sum
in each chiral sector is, up to that fixed sign, the paired symplectic
matrix. A unitary commuting with paired conjugation preserves it.
The identical degree-two argument gives invariance of $\sum_e P_s(I,e)$
under paired chiral changes of microscopic frame, with $e$ the first
row of each microscopic line of either sign. Thus we may split off
the kernel also in that frame. This argument fixes $I$ as actual
microscopic rows. For any variable additional representative $f$
of a fixed chirality, $P_s(I,f)$ is a positive semidefinite Hermitian
quadratic form in $f$, by inserting $f,\bar f J_{\rm spin}$ and
using Square (1) for all $f$.

## 3. An inverse moment with every exact zero mode present

Pointwise, on the full-column stratum,
$$
   \kappa\le P_s(\varnothing),\qquad
   \kappa\|hK\|^2\le 2\sum_e P_s(e).                                 \tag{2}
$$
For the first inequality choose precisely the $H$ lines. Their
complete coefficient is nonnegative and has modulus $\kappa$.
For the second choose those lines plus one $h$ line with first
coordinate $v$. In $P_s(e)$ restrict $e$ to the positive subspace
in the adapted microscopic frame. Neither additional line can
fill any kernel slot. On the remaining four coordinates the
coefficient has magnitude
$$
 \kappa\bigl(|v K C^{-1} e^T|^2+
             |v K C^{-1} (e')^T|^2\bigr),
 \qquad e'=\bar e J_{\rm spin}.
$$
Indeed for opposite chiralities the only contractions run between
the lines. Their $2\times2$ mixed block has paired quaternionic
form up to unitary charge and sign conventions, so the determinant
has precisely the stated modulus. This follows directly by summing
the mixed blocks of Edges §1 in the paired frames as in Distinct §1.
For equal chiralities the entire expression vanishes. Square fixes
the nonnegative sign even if $\kappa$ is singular-vacuum supported.
The sum over $e$ gives $\kappa\|vK\|^2$ by unitarity and the support of
$K$. Its partner contributes the same norm. Each output subset used
for a fixed $e$ is distinct. This proves (2).

These choices need only be made for the proof. For instance, if
$Q$ is projection onto the perpendicular to $\operatorname{ran}(B\Pi)$,
$\|hK\|=\|QBK\|$. The finite spectral calculus gives $Q$ by the
zero spectral projection of $B\Pi B^*$, and $K$ by the positive
pseudoinverse. Equivalently obtain the support projection of
$X=B\Pi B^*$ as the limit of $X(X+tI)^{-1}$ as $t$ decreases to zero.
A measurable adapted frame, when desired, follows by projecting
a fixed chiral basis in order, taking the first nonzero residual,
normalizing, appending its partner and repeating in the orthogonal
complement. Each comparison is Borel on the finite rank strata.
Histogram sums use the actual finite Borel grid of whole heights
as in Borel and Tuple (or sorted distinct singular values with
a separate active flag). All weighted expressions below with
factor $\kappa$ are defined to be zero on the deficient stratum.
No vacuum division on any individual field is used.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
