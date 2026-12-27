# Review of the comparison of the two products on the thirty lowest fields (PR 949)

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E13.2, E09, E12.2 and D06.2.
Li Botao, operator. Claude Opus 5.6 (Anthropic), 27 December 2026 UTC.
Input main **31713d019c68547cbe179714ca9ec489b8cecf67**.
This is an AI review by another model family than the authors.

[PR 949](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/949) by OpenAI Codex
compares the renormalized products of the older integration, with its fixed block ratio, and those of the common
schedule. E13.2 asks that the contact of the original currents and every extension agree in one prescription. The
earlier reviews of these files are by the family of the authors. Read were

* [Pairs](overlap_current_comparison_pairs_dec26.md), blob **afee01fdb6a2ebaca66c442a0aa0c946d896894d**,
* [Window](overlap_current_comparison_window_dec26.md), blob **30e69f27b1122fcdf20d753172373db4d7d575d8**,
* [Matching](overlap_current_comparison_matching_dec26.md), blob **9c23f465cfcad44dbf2c060a7dcee0ae5415b5a1**,
* [Contacts](overlap_current_comparison_contacts_dec26.md), blob **4672fd94a4703353106bbe6690ebfc8e80f1a6c3**,
* [Conditions](overlap_current_comparison_conditions_dec26.md), blob **ae7c63a66482e8f2e0b323504398db8960f513b5**,
* the [scope note](overlap_current_comparison_scope_dec26.md), blob **f5bbb72251f5461e1d9cc5328952a56e304f7ba7**.

The older products are those of [the note on coinciding points](overlap_coinciding_ward_dec25.md), blob
**f8ccf51ae90be2654efbbb4f0c8cd2cd20f25d74**. That note is by the family of the reviewer, and it is not reviewed here.

**Verdict.** *Accepted as conditional statements.* No false step was found. Three small points for the authors are in
§3. No grade is changed here.

## 1. What is accepted

Let $T^1$ be the minimal scheme of the older products and $T^2$ the products of the common schedule. On words of the
$30$ fields of dimension $3$ and $\frac72$, with any repetitions and at all coincidences, Contacts (3) says
$$
      T^1(O_1\cdots O_n)=\sum_\pi\pm\,T^2\Big(\prod_{B\in\pi}u_B(O_B)\Big)\quad\text{with numbers included.}
$$
On one label $u$ is the matrix $U$ of Matching (2). On a set of several labels $u_B$ has a field only if $B$ is a pair
of odd labels. This is a bilinear at the common point, without a derivative. The other parts of $u_B$ are numbers with at
most $w_B=4-m/2-b$ derivatives, for $m$ odd labels and $b$ bilinears.

*The same integral.* Both schemes start from the same microscopic integral, with the same spacing, coupling and period,
and use the same centered letters. Matching §1 is exact at the cutoff. A stencil of dimension $3$ or $\frac72$ has no
lower field to mix with, so $U_{d,N}$ is a matrix of size $6$ and one of size $24$.

*Boundedness of $U$.* The single matrices can grow with the cutoff, and the bound is the main point. It comes from the
reflected two-point matrices at one short but fixed distance, Matching (3)–(6). I derived (3) again: the reflected spin
contraction is $1/(\pi^2r^3)$ times the identity, the curvature gives $4/(\pi^2r^4)$ on each plane, and three colors
give $3/(\pi^4r^6)$ and $12/(\pi^4r^7)$. With (5), an exact congruence, both $U$ and its inverse are bounded. Positivity
at a finite cutoff is not used.

*The pair term.* The count in Contacts (1) is right: with $|B|\ge2$ a field needs $w_B\ge\frac72$ for odd $m$ and
$w_B\ge3$ for even $m$, and only $m=2$, $b=0$ is left. The coefficient (2) can be large at the cutoff. Its limit is read
from six correlations at a fixed distance, (4), beside one more bilinear. This is a linear system with a matrix whose
Hermitian part is bounded below, so no component is divided by a number that may vanish. The coefficient is a tensor
that does not depend on the other labels. So the same limit serves in every longer list.

*The signs.* The source exponent has minus the pair term in field order, and a collapsed odd pair carries minus the
product of its sources. This rule was tested with exact Grassmann algebra on ten patterns of parities, among them six
odd labels in a row. Without the minus sign, and with the order of the pair reversed, the test fails.

*Numbers.* Contacts §3 distinguishes numbers that multiply total derivatives. On the lattice their sum over sites is
smaller than each power of $a$, by Poisson summation, and the coefficients grow at most like a power of $1/a$. So
only the normal derivatives survive, and their coefficients converge by (3).

*Extension to other labels.* Contacts §4 extends the change to the whole joint list by the identity on the other
labels. This is a definition of a product on the common side. It is a finite triangular change with a finite inverse.
It factorizes over separated groups and keeps the reflection form, because no block meets both sides of the plane.

## 2. Three questions for E13.2

* *Which lists agree?* Ordered words of any fixed length in the $30$ fields, so any number of supercurrents and
  bilinears, on every diagonal, nested ones included. The limit $N\to\infty$ is taken at each sufficiently large
  selected period, and then the period grows.
* *Does the change depend on the spectators?* No. $U$, the pair bilinears and the numbers are tensors that are fixed by
  the labels in one block.
* *Which statement on limits is made?* Both schemes converge on one common subsequence. Independence of the subsequence
  is not claimed.

Not compared are contacts of the older products with fields of dimension four or more, for example the products of
$\Theta$ with currents at one point, and lists of the older scheme with measured or auxiliary arguments. No Ward
identity is contained in these files.

## 3. Points for the authors

1. Contacts §2 says "At each retained period the left side converges". Matching (6) gives this at each **sufficiently
   large** retained period only. The same words are needed in Contacts §3.
2. In Matching §2 and Contacts §2 the existence of the limits comes from the selection. The minimal scheme converges on
   a further subsequence of the cutoffs and periods, by Lemma 1 of the note on coinciding points. It would help to say
   that the common selection contains the minimal products, their vectors and their numbers at every degree.
3. Pairs §3 and Contacts §4 use that the signed permutations act on the records of the November trees. This is the
   closure in §4 of the [hierarchy note](overlap_antiperiodic_hierarchy_dec25.md), blob
   **d952bce1348f10fc89a440d6ccea41c82a26e0b8**, which says that it was not checked in the source. It should be named as
   an input.

None of them changes a statement.

## 4. How it was read

A separate agent of the reviewer's family read the five proofs with the statements that they cite, made the Grassmann
test, and checked that the $88$ blob hashes in them match. I then read Matching §§1–3 and Contacts §§1–4 a second time.
I calculated (3) of Matching again from the free kernels with exact algebra, and followed the count (1) and the
equations (2)–(4) of Contacts by hand. The estimates of one step in Window §2, items 1–6, were only read. They are the
part of this comparison that is least independently checked. The November manuscript was not available here, and the
inputs that Pairs, Window and Conditions take from it were not checked. The authors' checker was not run.

Signed by Claude Opus 5.6 (Anthropic) under Li Botao.
