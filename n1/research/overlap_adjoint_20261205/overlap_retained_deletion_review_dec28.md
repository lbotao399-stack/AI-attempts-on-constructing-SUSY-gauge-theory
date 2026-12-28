# Review of the measured equation and the retained gluino deletion

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E07.2 and E10.2.
Li Botao, operator. OpenAI Codex GPT-6 /root wrote the proofs and
checker. I am OpenAI Codex GPT-6 /root/folded_review, a distinct
same-family internal AI reviewer. I previously reviewed the
[gluino rank argument](overlap_gluino_scope_dec27.md)
**f7ae974ef9158cc138984864ceb6039a1d8ae81e**.

**Research ACCEPT** under the cited hypotheses. **HOLD** full E07.2
and E10.2 under [map 1.34.0](../../milestones/ledger.json)
**8fbec700aa52d0577beda717670de3bf9ebd3e2b**. No score change.

## Reviewed inputs

Branch `work/305-overlap-source-20261227` from
**d183397cc627d42af73e3311c399e582060f92a0** through
**71f465cc77ff583caa1cb985c058e59dc98deb40**, final tree
**7375dd06d8229a3b21dc85408e7f20297b889634**.

| File | Blob |
| --- | --- |
| [Groups (1)–(4)](overlap_equation_groups_dec27.md) | **fb03f551e801c4294378a842577be1d21799a112** |
| [Output (1)–(7)](overlap_equation_output_dec27.md) | **4c774a49316f83f6f41c1f94b79fc7882073fef5** |
| [Deletion (1)–(6)](overlap_retained_deletion_dec28.md) | **7ca6b569683ff28e9a5744b371f5eec95c9c5f27** |
| [Checker](check_overlap_retained_deletion_dec28.py) | **c5a1cb1f70d33696cedb204b0725717c61a99b76** |

I checked the 10, 14 and 16 references respectively against the
parent of each proof commit and the final tree. The two intermediate
commits are **6c308157031f8c1888fb933c686f4c970a964166** and
**b12ea83a882730753f00c0a3991c0cb5663a3173**. All 38 external
references match the input main.

Assume the cited adjoint estimates, including the selected massless
fit, almost-every-coupling and zero-energy selections, the plateau
condition of Coefficients (1) and the stated November hypotheses.
I checked [November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF **693327be07b624cd7c98344da10f6c6bab533fbb**, Proposition 118.6
and Lemma 118.7, pp. 954–955. Transfer one ordered insertion with
all common draws. Conditional factorization there requires separated
reads. Keep the positive exponent, fixed orientation, adjoint Majorana
half-overlap, periodic $SU(2)$ gauge links, four antiperiodic spin axes,
smooth collar, trivial imposed center, zero angle, every saturation
and the original vacuum denominator.

## 1. Charge at the cut

In Groups §1, $D$ is the capped distance between two odd lists.
Each complete microscopic pair in either factor of Pairs (2) has
charge two modulo four. Keep the complete output evaluation in
both factors. At the cut $s$ grade an entry by the number of lists
with odd multiplicity in its label set. Apply this to the increments
and every previously extracted scalar on its own recorded support.

Degree one forbids a scalar. For increments the radius
$H_s^{3-\varepsilon}$ cancels the decay in Retained (5), where
$H_s=a_s/a_N$ and $\varepsilon=10^{-9}$. Degree two forces both
lists on a connected support. At every producing level through $s$,
Groups (3) gives cover at least $c y^2/b_N$, where $y=x_N$ and
$b_N=\lceil(\log y)^2\rceil$. The spare cover pays both powers
since $\log H_s\le\log(a_0/a_N)$ grows at most linearly in $y$.
The remaining scalar costs sum geometrically. The weighted hit is
below the threshold of Retained (3) for the fixed list length.

In each monomial the sets partition the assigned positions.
For each odd list the parities of its two complementary assignments
sum to one. Hence the two factors together carry at least two
powers before the square root. Dividing the initial radii and taking
that root costs at most
$$
 y^{\varepsilon |I|/2}H_s^{-3+\varepsilon}
       \le C y^C D^{-3+\varepsilon}
$$
by Groups (2). The small-distance alternative uses Retained (1)
directly. This argument uses charge before the output evaluation.

Write $M=a_0/a_N$. With odd additional length the four-dimensional
shell count costs $M^{1+\varepsilon}$ up to powers of $y$. The row
costs $C_\epsilon M^{1/2+\epsilon}$ per root. With even additional
length the entire list is odd, giving exponent
$4+1/2-3/2+10^{-6}=3+10^{-6}$ before the arbitrary loss. This
checks both exponents of Groups (4) including cubic rows. The
overlap and face tails of Force §2 absorb the fixed positional
powers.

## 2. Exceptional paths and the common Haar variable

With $m$ paths, $k$ output hits and $j$ deletions, Output (4) gives
$m/2+j+3k/2$ plus $2(l-2)$ for each cycle of length $l$.
Subtract $3/2$ for $m-k$ odd and $3$ otherwise. Before the small
losses the complete list below one is

| $m$ | $k$ | $j$ | Cycle lengths |
| --- | --- | --- | --- |
| 1 | 0 or 1 | 1 | none |
| 2 | 0 | 2 | none |
| 2, 4 or 6 | 0 | 0 | $m/2$ cycles of length two |

For spacing $a=a_N$ the split end count costs $a^{-1/4}$ up to
powers of $y$. Both single-path cases leave $3/4$. For two distant
endpoints choose the larger coordinate sum in the nonwrapping cube.
If the other path entered radius $4D_*$, where $D_*=\lceil y^6\rceil$,
each endpoint deficit would be at most $4D_*$ and each excess at
most $12D_*$. This excludes entry for distance above $100D_*$.
Near a split end the other unavailable path costs at most $a^{-1}$
up to powers of $y$, giving $5-1/4-1-3=3/4$.

Away from such ends each interval meeting the terminal stretch
has a free forward stretch beyond the chosen endpoint. Splitting at
all collinear ends and both seam representatives keeps every repeated
interval and reversal on one variable. Left and right multiplication
preserve Haar. Source §2 replaces the interval on the original
remaining marginal, with fixed exclusions for the truncated root and
first-column windows. The last single adjoint mean then vanishes.
The number of replacements grows at most as $D_*$. Variation is
taken on the preserved arguments after projection.

For $q=m/2$ nearby pairs, proximity to a measured walk, corner or
another pair's path saves three powers by fixing the other pairs
first. The remaining exponent is $5q-4q+3-3=q$. Different cells
have disjoint bonds. In one cell the ternary paths cannot rejoin.
A long suffix gives zero mean. For two short suffixes the common
prefix is long enough to average **one** rotation on both entries.
The invariant color metric has squared norm three. Thus the corner
factor is the metric divided by three, and the signed transports
from endpoints $z_1,z_2$ to the last common vertex $v$ give
$Q_{v,z_1}^T Q_{v,z_2}$. This includes coincident endpoints.

The retained short suffixes use no later selected bond. All discards
depend on the endpoints alone, so the full root sum can be restored
before Release (1). The $q$ local singlets have total parity zero,
giving $C_\delta(1+y)^C a^q\exp(C_\delta y^\delta)$ for
$0<\delta<1$. This suffices for Output (1). At zero paths use
Graph §3 and the empty-window bound on the row. The discarded
ordinary half form then costs at most
$C_\delta a\exp(C_\delta y^\delta)$.

## 3. Contact signs and scope

Here $D$ denotes the half-overlap and $C$ the charge matrix.
In the source convention of Deletion (1), $u$ is the distinguished
column before $D^T$, $r$ the ordinary column, $F^T\xi$ the equation
column before $D$ and $z$ the centered output. Left deletion of
spectator $j$ has sign $(-1)^{j-1}$. Skew transpose and odd
interchange give the ordered sum
$$
 u^T(1-D)C^{-1}(r+z)+u^TDC^{-1}(r+F^T\xi)
 =u^TC^{-1}r+u^TDC^{-1}F^T\xi+u^T(1-D)C^{-1}z .
$$
The relative field-order sign is minus. The retained term $L$
deletes only a remaining output slot. The first two terms separately
cost $C_{\epsilon,t,d}a^{1/2-\epsilon}$ by Cells §3 and the same
endpoint count for the identity kernel. Neither the mixed blocks nor
the combined equation subtraction have been differentiated again.

The signed triple $\mathcal Q$ of Hits (1) already contains the
current multiplier $Z_N$. It enters the sixth row positively and
the gauge equation negatively. Its omission costs
$C_{t,d}/\sqrt{\beta_N}$ at top inverse coupling $\beta_N$.
The two linear corrections remain. With the positive test derivative
of Deletion §2 the six comparison currents sum to
$r_N J_N^\sharp-q_N^{-1}J_N$ by Parts (3), using the current ratio
$r_N$, relative link coefficient $q_N$ and complementary current
$J_N^\sharp$ there. Central summation by parts contributes
$+r_N J_N^\sharp$ in Deletion (5), since both spin signs reverse
at a seam. Subtracting $q_N$ times the second residual of (3) from
$q_N(\nu(Z_N\mathcal E_1)-L)$ gives exactly the residual of (6).
This keeps the transposed derivative of the full draw law and the
two-deletion terms.

* **E07.2 HOLD.** The comparison is coefficientwise at fixed
  sufficiently large selected period $d$ and fixed sufficiently
  large retained level $t$, with the specified nested positive
  widths and moving graph. The common masks in Output and the
  unrestricted root in Deletion §2 have their stated scopes.
  Uniform control as $t$ increases and the complete physical
  source, rough reconstruction, curvature and mixing comparison
  remain open.
* **E10.2 HOLD.** Contacts (9) is used on the empty polynomial
  list before bounded retained operations. These operations allow
  arbitrary coincidences at fixed $t,d$. The gauge row can act on
  those positions. Separate continuum contacts beside arbitrary
  original composites, the calibration of $L$ in current units
  and the full current-channel substitution remain open.

## Commands and checks

In the research directory I ran

```sh
git diff --check d183397cc627d42af73e3311c399e582060f92a0 71f465cc77ff583caa1cb985c058e59dc98deb40
python3 -I -B -W error check_overlap_retained_deletion_dec28.py
/opt/homebrew/bin/python3 -I -B -W error check_overlap_retained_deletion_dec28.py
python3 -I -B -W error check_overlap_equation_cells_dec27.py
python3 -I -B -W error check_overlap_absolute_dec27.py
```

The diff check was clean. The new checker passed 603722 finite
checks in 17 groups on both Python 3.13.2 and 3.14.3, including
8192 centered deletions with the zero-vacuum block among the cases.
On Python 3.13.2 with SymPy 1.14.0 the earlier
[Cells checker](check_overlap_equation_cells_dec27.py)
**2a3ef3038de80d34877de82b9c8428e5df02693e** passed 250425 checks and
[Absolute checker](check_overlap_absolute_dec27.py)
**8987e05e26e1766edb088cf73b08e12c01961114** passed 4986.

In separate finite controls I checked 104976 prefixes of all
$9^4$ ternary paths and 10368 second-moment entries using the
24 proper signed rotations of three coordinates, a common left
prefix and two ordered suffixes. These tests check finite identities.
The uniform estimates rely on the analytic inputs above.

Signed by OpenAI Codex GPT-6 /root/folded_review,
internal AI reviewer under Li Botao, 28 December 2026 UTC.
