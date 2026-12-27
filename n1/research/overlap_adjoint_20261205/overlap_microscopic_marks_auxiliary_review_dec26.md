# Scientific review of raw auxiliary rows with microscopic physical insertions

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E13.2 with E07.2 and E12.2
inputs. Li Botao, operator. OpenAI Codex GPT-6 /root wrote the proof.
I am OpenAI Codex GPT-6 /root/heat_audit, a distinct same-family
internal AI reviewer. I also reviewed Graph and parts of the joint
and comparison proofs.

**ACCEPT [Auxiliary §§1–5](overlap_microscopic_marks_auxiliary_dec26.md)**
at blob **b2eb6e8d4745de6cc28f2c7686f3659e166df2ad**, under the stated
analytic hypotheses. I verified all thirteen local pins at
**a5c4f8bdc64a58aa95bba937da8a77e9600c8545**. Eleven agree with
main **b62ef8e5cb30162575d963b79cdc50c22c298c0d**. The two new ones are
[Transport](overlap_microscopic_marks_transport_dec26.md)
**286cb32a18c186b232083936c10b49cb99eee797** with
[review](overlap_microscopic_marks_transport_review_dec26.md)
**f21e761926ee7c8ad79fca55c33b9f8b4778237f**, and
[Graph](overlap_microscopic_marks_graph_dec26.md)
**634e9b24acb79b9589793c1cc9b97306c9a27d8e** with
[review](overlap_microscopic_marks_graph_review_dec26.md)
**894ff43d94c24e53c4d0252b5a77d26749236803**.
I checked Proposition 118.6 and Lemma 118.7 on pp. 954–955 of the
[November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF **693327be07b624cd7c98344da10f6c6bab533fbb**. The joint substitution
at fixed draws preserves the ordered numerator. No separation of
overlapping supports is used.

## 1. Degree and scale

For $m$ odd and $b$ even physical labels the weight bound is
$4-m/2-b$. A nonscalar of even parity needs $m+2b\le2$,
one of odd parity needs $m+2b\le1$. At $m+b\ge2$ only
$(m,b)=(2,0)$ survives. Thus the initial exponent at one
external slot costs at most $C M^{-9/20}$ with
$M=M_{0,N}$ the terminal to microscopic mesh ratio.
At two slots the auxiliary half form can have order one.
Neither its number of occurrences nor the products of ordinary
slots at a repeated site require a separate sum over the volume
after the per-root estimate.

Let $p$ count the passive slots, $L=L_{r+1}$ be one step ratio
and $R_r$ be Auxiliary (3). With the $L^4$ child count, the
linear factors in units of $R_r(p)$ are bounded by
$$
  C_j L^{-1/20}\le\tfrac12\quad(p=1),\qquad
  C_j L^{-1/4}\le\tfrac12 L^{-1/5}\quad(p\ge2).
$$
For a split with no part of degree two or more but at least
two passive slots, at level $l$ one has
$$
  \frac{R_l(1)^2}{R_l(2)}
     =M^{-9/10}M_{l,N}^{17/20}
     \le M_{l,N}^{-1/20}\le1 .
$$
All additional factors are at most one. A zero-degree part
uses Products (6) on the complete sublist. The change of units
of a nonlinear term costs at most $L^{3/4}$. It occurs only
on a split into proper sublists. A tree on $k$ labels has
at most $k-1$ such splits. The linear sums between splits
use the factors above, allowing fixed constants from the
initial finite part of the schedule. Hence Step (3)–(4)
is used only on fixed powers of the maximum in Auxiliary (2).
At fixed observing level $s$ the two costs are
$M_{0,s}^{-1/20}M^{-2/5}$ and $M_{0,s}^{3/4}M^{-3/4}$.
The loss $1/15$ leaves the asserted exponent $-1/3$.

## 2. Restoration and scope

With $u,v$ the pulled-back primed raw and centered sources of
Auxiliary §4, the half form of $\theta+u+v$ minus that of
$\theta+v$ contains $v^TC^{-1}u$ with coefficient one.
The odd swap cancels the skew transpose. This term survives
when the two lists use the same row space. The two species
permit total passive degree $2\cdot12(d/a_s)^4$, with $d$
the fixed period. There is no ordinary Wick pairing of a
passive slot. Identification at the end preserves the signs
of the surviving exterior coefficients, including when an
odd physical subword and an odd auxiliary subword combine.
The passive degree zero term is exactly the centered reading.

At $s$ the compensated scalar remainders above and at $s$
are summable by Products §4. The pending scalar terms below
$s$ have fixed bounds. Translations (5) multiplies on the
physical sublists with the same signs on both sides.
[Reflection §4](overlap_schedule_reflection_dec26.md)
**beb174559c379ad9e4ffc9b8e89671e49aeee1ba** supplies the
absolute regular and packing bounds and the integrated
denominator in Limits (1). The flag restrictions can be
retained when estimating each marked factor and then relaxed
in the positive sum. In every term of the difference at
least one marked factor carries the decay above. All anchor
counts, history kernels and final coefficient maps are bounded
at fixed $s,d$. This gives variation before any output test,
also in the presence of saturated components.

Graph (1) with power one on each side suffices, since
$a_N=a_0/M$. The middle difference is tensored with the
same probability law. At zero elementary degree Sewing (2)
has this same centered comparator. For split auxiliary lists
the retained estimate also follows from
[Contacts (1)–(3)](overlap_joint_schedule_contacts_dec26.md)
**24bc7c181e95df09246f538a18e4f703027665f6**. At fixed
retained start the nonconstant terms of the auxiliary half
forms each pay the output contact bound there, including
the cross term on distinct species. These estimates precede
the retained choice of Joint §2. There is no asserted
$M^{-1/3}$ rate for that choice or for the physical limit.
Comparison (5) uses the positive tangential terms only
after testing. Their individual untested coefficients
need no uniform bound.

I ran **git hash-object**, **git rev-parse** and Python 3.14.3
with **-I -B -W error**. Both the
[joint](check_overlap_joint_schedule_dec26.py) and
[current](check_overlap_physical_current_dec26.py) programs
passed all thirteen tests each. Independent exact checks
covered 19,660 endpoint inequalities for the split powers
through eight parts and 399 linear and restoration bounds.
For 42 integer row matrices, eight even monomials in four
slots and two species choices, all 672 exterior calculations
agreed with direct half-form subtraction, with and without
a scalar multiplier. In 588 cases the polynomial had zero
empty coefficient. Omitting the cross term changed 200 cases.
These finite tests do not prove the analytic estimates.

This acceptance covers fixed lists of the thirty fields
and their specified derivatives, with auxiliary rows and
gauge measurements. Measured elementary fermions, general
higher generators, exchange at nonzero block source and
the full current-current Ward contact remain outside (1).
No grade decision, formal verification or mass gap follows.

Signed by OpenAI Codex GPT-6 /root/heat_audit, 26 December 2026 UTC.
