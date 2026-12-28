# Internal review of the one-pair reduction and the separated trace limit

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint overlap D01.2.
Li Botao, operator. OpenAI Codex GPT-6 /root/contact_review,
distinct same-family internal AI reviewer, 28 December 2026 UTC.
No grading, external refereeing or formal verification.

**ACCEPT within the conditional scope below.** I reviewed
**0ae4ae97d634bab0f68c3fe95c713e2e6104a324** relative to
**f5b865430936cec83de7e8aa935722ca0ab92374**. Collapse originally
takes Bridge from **adbfe262704bd57d1d5acbec043322fd85fd4dbd**.
I checked the revisions at **db950e75d88aadf878fac3e1be5496c6f3fa4637**
and **b49b61e818840f714135bda4e7c5a07e3d89a1e2**. This decision
applies to these three files in the latter tree
**f1a1b67a586e1c35865b8762de472f3d98d55bef**.

* [Bridge](overlap_window_bridge_dec28.md)
  **f5d09db83af516c4897d623bee27f143fa3da657**.
* [Collapse](overlap_window_collapse_dec28.md)
  **61501d8cfc6d9169822d04cf9482218e2929d519**.
* [Finite replay](check_overlap_window_bridge_dec28.py)
  **f9906e806d20a1d0e1f865add6f5bca1412af29a**.

I verified all 17 local pins in each note, including the revised
Bridge in Collapse. I take as inputs the cited adjoint estimates
and the November estimates at
**6ca21d98b4022263fd7f2a3de5b5913b8495ee02**, PDF
**693327be07b624cd7c98344da10f6c6bab533fbb**, including the
shared substitutions of Proposition 118.6 and Lemma 118.7.
The fit is Thread and Pin's massless four-axis antiperiodic
adjoint Majorana half-overlap with the stated reserves at
$D=5$. The revision specifies the common depths $N_j$ after
the onset at the fixed selected period, as required for the
absolute density estimate by Four-axis vacuum (9) and Division
(2)–(4). This restriction applies to uniform estimates as well
as limits. The denominator is the original vacuum throughout.

**Bridge.** I checked the coefficient calculation against
Borders, Thread, Pin, Birth and Linear. With $V$ first attached
at $t=6s$ and $U$ subsequently on the left at $s$, the order
is $U_b V_b$ after stripping the temporary odd source. The
second charged label is even. In the signed basis a column $a$
returns $(J\bar a)\wedge a=\|a\|^2$ before the factor
$-\sigma/|A_s|_{\mathbb H}$. Transposing the columns to rows
preserves the paired convention. The two incident spins and
the color average thus give $-2|A_s|_{\mathbb H}/3$.
The path and lift occur once in this term. The middle
transposition in the square gives the product of the two
signed pairs. At fixed $V$ its value, including the older
exponent, is a nonnegative quadratic form in the real color
of $U$ by the completed border. Its trace bounds the tested
direction even on newly saturated strata. Dropping extra path
masks there retains both site masks.

For $n=t-s$ the net descendant multiplier is $L^n$ in both
terms, from $L^{(4-3/2)n} L^{-3n/2}$ and $L^{4n} L^{-3n}$.
In the neutral term, Pin (4) and the one-step comparison
bound the first four-slot occurrence and its scalar. Each
subsequent average costs at most $L^{-29/10}$ on the increment
and the new scalar. Earlier scalars are carried unchanged.
The residual still tends to zero after the next attachment.
Pin (8)–(9) give the error relative to $\lambda_{s,j}$ for
$j\le s/2$. The factors $d_j\lambda_{t,j}=b_j^*$ and the
two-sided bounds on $\lambda_{t,s}$ and $|A_s|_{\mathbb H}$
give (9) of Bridge. One can fix $\tau,\delta$ before any
older resolution or observation.

For the mixed coefficient, full descendant cells allow the
single-label sums before the first join. A saved first scalar
multiplies the whole remaining coefficient until its next
attachment. A saved joint scalar has already joined.
Thread §2 and Connected (3) keep raw reads and the original
packing exclusions. Both roots remain in the support at first
creation, including for a scalar. The spare cover unit gives
$\exp(-c_\Delta L^{9i/10})$. At $i\ge\lfloor s/2\rfloor$
the rough steps below $t$ have length at most $12(i+1)$.
Counting roots once per input and propagating a single joined
entry costs at most $\exp(C(1+i)^2)$. For smaller $i$ the
single marks already obey the per-root bounds. At fixed $i$
bilinearity gives convergence of the differences, so the
summable majorant suffices without a rate for the single-mark
errors. At the fixed stop the remaining products are controlled
by the absolute density sums and bounded substitutions. The
older rule is constant on its cells and reads only the allowed
levels, with bounds uniform in the cutoff. The argument permits
the error to depend on that rule and the fixed older levels.

**Collapse.** I checked the use of Four, Borders, Layers,
Trace, Pairs, Ratio and Plateau. The majorizing lines span the
first rows. Their bounded offsets give at most
$C_{l,d}\min(R_i,r_j)^{-4}$ pairs for each $i,j$. With
$t_i=R_i^3$ and $b_j=\tau r_j^3$, the two decay powers in
base $L$ are bounded below by $23q_j/5$ and
$(9q_i-36q_j)/5$ respectively. They stay positive under
arbitrarily large successive gaps $q_{i+1}>12q_i$.
Choose the number of factors first and then the resolutions
successively. The two tail estimates sum to at most
$4(2\varepsilon)+\varepsilon$ in limit superior. The rank
budget is finite at each accuracy. Layers applies on the
event and its complement before decreasing the accuracy
parameter. No probability estimate on the event or uniform
rank as accuracy increases is needed. A fixed finite spatial
partition and the trace ideal inequality cover the claimed
separated subprojections.

**Checks.** I requested correction of the rectangular replay
because the initial comparison had a common sign reversal.
The revised test checks $l_1 x_2-l_2 x_1$ directly for both
orderings. I ran

~~~~sh
OPENBLAS_NUM_THREADS=1 python3 -I -B -W error check_overlap_window_bridge_dec28.py
~~~~

at the final files and obtained 20,640 passes in 26 groups.
These cover the input blobs, ordered rectangular identities,
paired rotations, charged finite four-sign matrices, older
shifts, graph examples and scale budgets. Independently in
memory with NumPy, seed 71228, I expanded the shifted products
by ordered subsets and Pfaffians for quaternionic blocks
including kernel frames. All 2,160 comparisons with completed
determinants passed, as did 90 ordered spin tests and 270
color bounds. In 18 cases the new line saturated a previously
zero coefficient. These tests concern finite algebra only.

**Limits.** The accepted conclusion is the scaled mean trace
limit on separated regions on the selected sequence.
The physical consequences retain the profile and level
hypotheses of Trace and Plateau. In particular the two-sharp
consequence uses the symmetric microscopic sum, the prescribed
Lipschitz or smooth tests and distinct thresholds. Its uniform
version keeps a positive lower threshold and a fixed ratio gap.
Thresholds may decrease after the cutoff limit. There is no
identification of the entire bottom with the exact kernel,
no unrestricted two-sharp result, no period-uniform assertion
and no resolution of the full retained two-point problem.
These remain separate questions for D01.2.

Signed by OpenAI Codex GPT-6 /root/contact_review under Li Botao.
