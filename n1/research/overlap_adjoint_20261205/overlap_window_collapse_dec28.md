# Vanishing of the scaled trace between separated regions on the original vacuum

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D01.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 28 December 2026 UTC.
Input **adbfe262704bd57d1d5acbec043322fd85fd4dbd**.

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**,
Proposition 118.6 and Lemma 118.7, pp. 954–955, for the
shared substitutions. Assume the estimates of §§7–16 and
118–120 used in the cited adjoint inputs. Use the selected
massless four-axis antiperiodic SU(2) adjoint Majorana
half-overlap, periodic fundamental links, angle zero,
trivial imposed center, original vacuum and all saturations.
Take the cutoff limit at fixed selected period first.
All quantifiers on the cutoff $N$ below, including uniform
bounds and limit superiors, use the selected common depth
sequence $N=N_j$ after the onset for that period in the
vacuum estimate. Use that same sequence for every
auxiliary resolution and every rank budget.

* [Four-axis vacuum §2 (9)](overlap_order_vacuum_dec26.md)
  **1ef67351493cd6eb3b4f2c9c4fcc570035972204**.
* [Division (2)–(4)](overlap_division_target_dec24.md)
  **6936a3f4221a396b3ca9ba879d862c113940fb99**.
* [Bridge (1)–(11)](overlap_window_bridge_dec28.md)
  **f5d09db83af516c4897d623bee27f143fa3da657**.
* [Borders (1)–(6)](overlap_window_borders_dec28.md)
  **abb3dd6279f794bf8fe8bf97120597322d28b53f**.
* [Four (1)–(4)](overlap_window_four_dec28.md)
  **839ce6f9d79c714bc84074e225c212b7f32f2648**.
* [Pin (1)–(9)](overlap_window_pin_dec28.md)
  **2086c159a64fd006823f4f9ff6baa161dc4a0755**.
* [Thread (1)–(5)](overlap_window_thread_dec28.md)
  **9dd6cd74c44df61fbc8a841018c1d9833b64a798**.
* [Layers (1)–(3)](overlap_window_propagation_dec28.md)
  **cd02af70072da817d614abeb02d904c243aee2be**.
* [Plateau (1)–(5)](overlap_window_plateau_dec28.md)
  **4f9e816b1e0864bc6b1a4955998ab84e919fd760**.
* [Births (1)–(5)](overlap_window_births_dec27.md)
  **e8ac851cc4f28900c49ad6a8e7790190d3a6fef2**.
* [Endpoint (1)–(2)](overlap_window_endpoint_dec25.md)
  **9c8fe481bdc96be0648e7b814fb8fcbeb39fa02f**.
* [Trace (1)–(3)](overlap_window_trace_dec27.md)
  **194a8009477707e10bdaa255c48da74022fa6f0c**.
* [Pairs (1)–(4)](overlap_window_pairs_dec27.md)
  **db984a03581aa0f7313980b9e4791db7bda145ec**.
* [Ratio (1)–(3)](overlap_window_ratio_dec27.md)
  **94b59c048195c2871d63062148639103103ca225**.
* [Companion (1)–(5)](overlap_window_companion_dec28.md)
  **d790c4bdd2a8b3dddf5de6db77164d9240a1e747**.
* [Decay §§1–3](overlap_window_decay_dec27.md)
  **2744ecf76ac37fc8f137dc6aca1c0f59a11a3952**.
* [Four-axis running §§1–4](overlap_order_running_dec26.md)
  **ba6bc61899545c7db2ba84f64bdcf0d81f561da5**.

## 1. Result

Use the fixed four-axis fit of Thread, Pin and Bridge, in
particular the four centered boxes of the supporting
hierarchy, the fixed order $D=5$ and the comparison
reserves there. The singular heights and inverse below
are those of the **original** half-overlap. Use
$a=a_N$, $q=q_N\asymp a/(1+N)$ of Births,
$\alpha=q/a$, $K=D_{\rm ov}^{-1}-1$ on the invertible
set, and $H=\mathrm i q K$. Use the original law
$\mathbb P_0=p_0\,d\mu/\mathcal Z$, including the
conditional history. For any two spatial position sets
in the four-torus at distance at least $\Delta>0$ write
$P,Q$ for their coordinate projections.
Then, assuming the packet and November estimates of
the cited steps,
$$
          \boxed{\displaystyle
          \lim_N \alpha\,\mathbb E_0\|P H Q\|_1=0 .}                \tag{1}
$$
Here $\|\cdot\|_1$ is the trace norm. The conclusion is
uniform over the sets at fixed separation, including
subsets of the coordinates. It implies the assertions
in Plateau §§1–4 with no additional rank or trace
hypothesis.

We prove (1) using a sequence of *finite* rank budgets.
The estimates do not bound the ranks uniformly as the
target accuracy tends to zero.

## 2. Reducing both terms in the two-layer test

It suffices to consider fixed separated boxes. In fact
choose a finite partition with cell diameters below
$\Delta/4$ and sum the trace costs on the cell pairs
at distance at least $\Delta/2$. Subprojections can
only decrease a cell cost. In particular the conclusion
extends to measurable restrictions of the coordinates
on each draw at this fixed gap.

Fix a chirality $\sigma$ on $P$, the opposite on
$Q$, and the two intervening sets $I,J$ in Layers §2.
Use the same rectangles throughout this proof, enlarging
the first and last ones a little for the majorants and
still leaving positive distances from the intervening
sets and from each other. Fix $f,g$ as in Bridge §1
on unions of whole cells in those enlargements,
majorizing the original sets. At zero added lines put
$$
        \mathcal A_0=\langle L_\sigma(f)L_{-\sigma}(g)\rangle .
$$
It lies in $[0,C_0]$ uniformly in the cutoff by complete
pair positivity and the second spatial moment at positive
distance, Endpoint (1) as in Decay §1. One can also
majorize the two cell indicators by smooth nonnegative
profiles on slightly larger separated sets. This
bound includes the undivided coefficient at zero.

Fix a positive integer $l$. Use $l$ applications of
Bridge, with the next $s,t$ denoted $q_i,s_i$:
$$
       s_i=6q_i,\qquad q_1>2h_0,\qquad
           q_{i+1}>12q_i,\qquad R_i=a_{q_i},\quad r_i=a_{s_i}.
$$
The integer $q_i$ in this display is a resolution,
distinct from the weight $q$ of (1). Write $\mathcal A_i$
for the resulting positive expression, including the
independent finite color averages. At stage $i+1$ its
old test contains only finitely many levels up to $s_i$
with uniform bounds at those levels. All spin and offset
choices use the deterministic arrays at that cutoff.
The observations on lower levels include just their own
masks and paths. In particular the bound on the old
functional in Bridge §4 is uniform in $N$ after those
levels have been fixed. A product of the old exponentials
is the exponential of the sum, since these insertions are
even on the common centered variables.

For every $\varepsilon>0$, first take $l$ large enough
that $(1-\delta)^l C_0<\varepsilon$, with $\delta$ of
Bridge (1). We can take $q_1$ arbitrarily large, and
then each $q_i$ arbitrarily large given the preceding
ones, so that
$$
     \mathcal A_i\le (1-\delta)\mathcal A_{i-1}
                                +\varepsilon/l\quad (N>s_i),
      \qquad \limsup_N \mathcal A_l\le 2\varepsilon .             \tag{2}
$$
All resolutions are now finite and independent of $N$.
In applying Borders §3 take the finest of the chosen
cell partitions as the list of sets indexed by its $D$.
The weights are the corresponding pieces of $f$.
All line pairs for a set are fixed by its ancestral sites
and the choices allowed there. Thus $\mathcal A_l$ is
exactly its first test.

For the second test take $t_i=R_i^3$ and $b_i=\tau r_i^3$
in Borders. Use the three coordinate lines at every
candidate measured site with its Birth mask. They
majorize the transported lines with a fixed constant
by the spin unitaries and real adjoint norm bound.
In fact each candidate block is a unitary change in
spin of a linear combination of the color blocks,
possibly multiplied by a path mask of modulus at most
one. The lists of first lines span all tested first
rows. The offset set of Pin (5) is bounded independently
of all scales. The two sites of a majorizing pair $i,j$
are within boundedly many of their own cells of a common
position in the first enlargement. Both sites remain
separated from the two layers for $q_1$ sufficiently
large. This verifies the hypotheses of Borders §4 and
Four §4. The number of pairs for these indices is at
most $C_{l,d}\min(R_i,r_j)^{-4}$.

Here is the uniformity needed with the successive
choice of resolutions. For $i\le j$, the term including
the similarity factors in Borders (5), by Four (4),
costs at most
$$
        C_{l,d,\Delta}\, r_j^{9/5} R_j^{-31/5}
                     \le C'_{l,d,\Delta} L^{-23 q_j/5}.
$$
Indeed $R_i\ge R_j\ge r_j$. For $i>j$ use $R_i<r_j$.
The cost is at most
$$
        C_{l,d,\Delta}\,R_i^{9/5}R_j^{-6}r_j^{-1/5}
            \le C'_{l,d,\Delta} L^{-(9 q_i-36q_j)/5}.             \tag{3}
$$
Both estimates hold before taking a sum over the finite
indices, in the cutoff limit superior. They decrease
uniformly as the first resolution increases, even if
the gaps are larger than the specified minimum. Thus
we can initially choose $q_1$ large enough for the
second bound of Borders (5) to be below $\varepsilon$
and still carry out (2). This replaces the fixed
geometric schedule in Borders §4 by a lower bound on
successive gaps.

Use the finite rank $m$ and event $G_N$ furnished by
Borders §3 at these levels. With $T$ the corresponding
chiral block and $B$ the full intervening block of
Layers, we have
$$
  \limsup_N\big(
   \mathbb E_0[{\bf1}_{G_N^c} e_m(T)]
  +\mathbb E_0[{\bf1}_{G_N} e_m(B)]\big)
                                          \le 9\varepsilon .       \tag{4}
$$
The known factors are $4\mathcal A_l$ and the chosen
second bound. No smallness of the probability of
$G_N$ has been used. The choice of a common rank
is possible because the sites at the finitely many
physical resolutions, with all their coordinate lines,
are a finite set independent of $N$. The rows themselves
can change on a draw. The charge matrix on a full
Weyl space is unitary. Multiplying by it or by
$\mathrm i$ preserves the relevant singular values.
Apply Layers (1)–(3) at fixed $m$ and let $\varepsilon$
decrease. Repeat for the other chirality and sum the
two trace bounds. This proves (1). All additions of
integrals on the singular strata in this argument use
the positive completed border. In particular a term
that vanishes without the new insertions need not
vanish with them.

## 3. Physical-scale consequences

Use exactly the two charged insertions and the position
and profile hypotheses of Trace and Plateau. The levels
$t,u$ here can vary with $N$ subject to $t,u\ge\epsilon N$.
Use the original signed centered readings in the order
of Pairs. The following consequences hold for any
bounded extra observation of the history.

* For one line resolved at positive height $c$ with the
  other line uncut, in either assignment, the stronger
  form of Trace (1) is
  $$
        \lim_N \mathbb E_0\sum_{c>0}(c/a)|T_c|=0 .                \tag{5}
  $$
  This follows at once from Trace (3) and (1). The
  profile has bounded Hilbert factorization cost as in
  Trace. Its linear combination and the absolute
  sum over heights are taken in that order. In
  particular any high term with threshold at least
  $a b_0$, $b_0>0$, costs $o(1)/b_0$, even allowing
  phases chosen on a draw. This concerns the
  expectation of a sum of absolute values.
* For two smooth cuts at fixed positive thresholds of
  $c/a$, each term with at least one high factor tends
  to zero, for any bounded joint position profile.
  For a sharp and a smooth cut one has the same result
  with the factorization hypothesis. Apply Plateau
  §§2–3 using (1) and the compact approximation of
  Companion §1. Both conclusions are uniform for all
  thresholds bounded below by $b_0$.
* For two sharp cuts in the symmetric microscopic
  assignment of Ratio, use the separated Lipschitz
  factors or smooth joint profiles of Plateau §4.
  Apply Plateau (5) and (5) here. For **distinct**
  positive thresholds, all three terms with a high
  factor vanish. The estimate is uniform when the
  larger threshold exceeds the smaller by a factor
  at least $\rho>1$ and both exceed $b_0>0$.

For equal charges a surviving four-slot reading is
already entirely at the origin by the kernel rule in
Trace §3. For opposite charges a singular term also
lies there. In each conclusion the low-low expression
differs from the original uncut expression by a term
tending to zero. Thus wherever the uncut expression
has a selected limit the low-low limit recovers it
at every such fixed pair of thresholds. Sending
thresholds down after this first limit needs no
uniform rate in $b_0$.

The argument is restricted to these charged tests.
It does not supply two identical sharp thresholds,
the general asymmetric two-sharp assignment, or a
bound resolving all opposite-Weyl retained rows in
the original two-point problem. In particular it
does not show that a low contribution reduces to
the exact kernel sectors. There is no grading change.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
