# Scientific review of the measured path count with distinguished contacts

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E13.2 with E07.2 and
E12.2 inputs. Li Botao, operator. OpenAI Codex GPT-6 /root wrote
the proof. I am OpenAI Codex GPT-6 /root/heat_audit, a distinct
same-family internal AI reviewer. I also reviewed Graph and parts
of the joint schedule.

**ACCEPT [Paths §§1–3](overlap_microscopic_marks_paths_dec26.md)**
at blob **81a2c532adc7f1fc7f9876c390b4c3911c732cd9**
under its stated hypotheses. I verified the ten local pins at
**0e525b4f710cbd4605c392ba2fdde6169d71695c**.
Eight agree with main **b62ef8e5cb30162575d963b79cdc50c22c298c0d**.
The additions are [Passage (1)](overlap_microscopic_marks_passage_dec26.md)
**a77fcfe5a7fd0940fa4e20453389234f87b0aa31** and
[Graph (1)–(3)](overlap_microscopic_marks_graph_dec26.md)
**634e9b24acb79b9589793c1cc9b97306c9a27d8e**.
I use the shared draws of Proposition 118.6 and Lemma 118.7 on
pp. 954–955 of the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF **693327be07b624cd7c98344da10f6c6bab533fbb**.

## 1. Geometry and multiplicities

[Blocking §§1, 3](uv20_exact_blocking.md)
**f1c9be16f985bef85869c7c86f04981537aa3ca4** gives, outwards,
the ternary digits of each coordinate offset from highest to
lowest place. At each place one completes the coordinate runs
for that digit. Every bond increases one coordinate by one,
and the lifted site stays between the lower corner and the
endpoint in each coordinate. This holds also inside a cell
abutting a seam. A reversed reading uses exactly the same bonds.
It would be incorrect to replace the nested path by a single
run per coordinate.

In the ordinary fundamental cube an arrow bounds every
coordinate of its initial endpoint from above by the
corresponding target endpoint coordinate plus $10D_*$.
For two endpoints on the cycle the two directed routes
give opposite inequalities. Thus the diameter in maximum
distance is at most $10lD_*$ for cycle length $l$. Periodic
distance can only be smaller. Since $aD_*$ tends to zero,
two distinguished endpoints on this cycle contradict the
fixed physical separation. There is no corresponding exclusion
of coincident ordinary endpoints.

Removing each vertex without incoming arrows either fixes
its target path during its sum or uses a terminal record.
The tube costs at most a constant times $D_*^3/a$ times
the stated polynomial. The end boxes fit since $aD_*\le1$
eventually. A short path costs at most a constant times
$D_*^4$. Thus the worst deleted vertex leaves $17/20$.
Each cycle needs only one unconstrained site and at most
a constant times $D_*^4$ sites per remaining endpoint.
In twentieths the residual powers with one or zero
distinguished endpoints are respectively
$$
  50l-10-80-4(l-1)=46l-86\ge3l,\qquad
  50l-80-4(l-1)=46l-76\ge8l .
$$
Both equalities at $l=2$ are sharp for this count.
Two distinguished endpoints there would leave $-4/20$.
The argument gives no such estimate for two coincident
equation–current contacts. At $m=1$ there is only a terminal
record.

## 2. The signed estimate

Include every observed microscopic walk in $E$, with the
actual vertices of the seam bonds. Enlarging $E$ by the
grid and polygons still has the stipulated size. On an
available path the backward stretch is within $2D_*$ of
its endpoint. No other path or observed walk uses these
bonds. The path itself has no repeated bond, and all its
coordinate spans are below half the period. Passage may
exclude the additional bounded number of windows in the
periodic metric separately for each term of Graph (2).
This does not require disjointness of the entire paths,
nor one common choice of bonds after summing the terms.

With all complementary data held the term is linear in one
adjoint transport, also for the inverse orientation. Its
Haar projection vanishes. The measured variables are functions
of the complementary data, and one projects each difference
onto those same variables before summing. The cost after
multiplication and the unrestricted endpoint count is
$$
    C a^{-K}a^{K+4m+1}(d/a)^{4m}=C d^{4m}a .
$$
The other tuples use property 1 on each whole projected
summand. The worst power after the two allowances is
$3/10-1/40-1/40=1/4$. This proves (4) on the indicated
projection. Taking absolute values before averaging the
available transport would remove the cancellation.

For $u=ab$ the ordinary mean and equation coefficients
of Family (1) are $u^{5/2}b^{-5/2}$ and $u^{3/2}b^{-3/2}$.
The local charge pairing of Insertions (2) on a clover
row of size $a^{1/2}$ therefore has respective powers
three and two, with the stipulated subpower losses.
One such linear row supplies at most one slot.
Paths (4) requires **both** properties of §3 for any
application. The count alone supplies neither the variation
of a summed current nor a change of the Ward contact.

I used **git hash-object**, **git rev-parse**, **sed**, **rg**
and **python3 -I -B -W error**. The [joint checker](check_overlap_joint_schedule_dec26.py)
passed all thirteen tests. Independent exact calculations
covered 126,125 systems of records through six vertices,
58,568 directed cycles and 252,250 power checks. Recursive
and digitwise construction agreed on 13,122 paths at widths
three and nine. In 640 boundary and overlap samples at
widths up to 81, all 1,024 available stretches missed the
other bonds and the fixed walk crossing the seam. There
were 384 signed tests on the adjoint action of the
quaternion subgroup, including perturbations of uniform
weights. These finite checks do not prove the analytic
inputs. No grade decision or formal verification is made.

Signed by OpenAI Codex GPT-6 /root/heat_audit, 26 December 2026 UTC.
