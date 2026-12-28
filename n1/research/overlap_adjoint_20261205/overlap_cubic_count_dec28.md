# When a multiply hit cubic still has unpaired paths

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E07.2, E08.2, E10.2 and E12.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 28 December 2026 UTC.
Input main **c39759e0eb7bb72e81b526037492e26dd45146b7**.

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

* [Paths (1)–(3)](overlap_unmasked_paths_dec28.md)
  **98f06b5d4b49ec73924d374882fc102e2e5a05f1**.
* [Cycles (1)](overlap_unmasked_cycles_dec28.md)
  **edf73b27a42be4fba8eabeb44ab9922c2c657a81**.
* [Parity (1)–(4)](overlap_unmasked_parity_dec28.md)
  **48f4f2d75e485cc761621879b077489eaf8fb23c**.
* [Cuts (1)–(4)](overlap_breaking_multiple_cuts_dec28.md)
  **b2eac653458dbc85b3ea132cec2440ecf4d03118**.
* [Mixed (4)](overlap_reconstruction_windows_dec27.md)
  **fa426851e80e9e05ddf72b0c772392007ab00435**.
* [Schedule (3)–(4)](overlap_schedule_step_dec26.md)
  **6733e4b85872a5f19ef58c725d7b51242c4d2bd8**.
* [Ratios (1)](overlap_schedule_breaking_dec26.md)
  **0992360b2935d173f30409d694a615f25f76e188**.
* [Paired §3](overlap_microscopic_marks_paired_dec26.md)
  **ab01574607e252b655977924dda45d43c00c6ace**.
* [Number §3](overlap_coincident_marks_local_dec26.md)
  **63265d27875b070485be750f12df15deb2480396**.
* [Integration (1)–(4)](overlap_breaking_multiple_release_dec28.md)
  **b6a87af824408c37ca3ca3f570dda2d7204a3a8f**.
* [Hits (1)–(7)](overlap_equation_hits_dec27.md)
  **aaa6602a288cf37a07038f4ee8e9718a9e2f71b0**.
* [Triple (2)–(5)](overlap_ward_contact_triple_dec28.md)
  **dda31d028e02d17063eff537620e3fdbbe68ce2a**.
* [Nested (2)–(3)](overlap_measured_nested_dec27.md)
  **907afb36d315d9771b3f07f3d11f3f81864091a0**.
* [Raw (1)–(2)](overlap_breaking_multiple_contacts_dec28.md)
  **0fc03bbe0142dbaa54a6c0993bfe3b3cc686099c**.

## 1. Keeping the full exponent up to an arbitrary fixed loss

Use the coefficient, placements and signed variation of Paths §1.
Write $a=a_N$ for the spacing, $M=a_0/a$, $y=x_N$ and $m_r=a_0/a_r$.
The selected period $d$, observing level $t$ and list are fixed.
Keep the entire output and history at $t$. For $p$ separated groups
of prescribed centered coordinates of odd size, $b$ nearby remaining
physical supports and $j$ exterior multiplications in Parity §1,
we first obtain, for each $\epsilon>0$,

$$
       \|\nu\|_{\rm TV}
            \le C_\epsilon M^{b/2-5j/2-3p/2+\epsilon}.              \tag{1}
$$

In particular a fixed loss per isolated coordinate is unnecessary.
This uses the pre-ratio choice in Paired §3 and Number §3 for the
total-root linear weight-three estimate. We spell out the product
because a single bound with exponent $3-10^{-9}$ on the paired
reading would still leave an error growing as a power of $M$.

At a step $r\to r-1$ above the stopping level $r_0$ of Parity,
let $L_r=m_r/m_{r-1}$ and $J_r$ be its index. Use the uninflated
odd-label costs of Parity (3), keeping the other small radii there.
The linear term in Mixed (4), with the inspection at radius one,
costs at most $2C_{J_r} L_r^{-3}$. The constant $C_{J_r}$ is the
one-occurrence bound at even weight three with the prescribed
cover reserve. A marked pair starts with charge two modulo four.
An odd subset has this same charge after meetings within its
group and with neutral inspections, so no scalar extraction changes
the estimate. Distinguishing one odd input and summing all other
hits gives the additional multipliers of Parity §2. By Schedule
(3)–(4), uniformly for $m_r\ge\exp(y^\tau)$, $0<\tau<1$,

$$
   p_{r-1}x_r^{-1/4}+2\exp(-S_r^{3/2})\le L_r^{-3}
$$

eventually. Here $p_{r-1}$ is that step's scale polynomial,
$x_r$ its running parameter and $S_r$ the flag parameter.
This uses the scale polynomial only on one step at a time.
A fixed number of insertion steps cost a fixed power of $y$.

The remaining product satisfies, for every $\eta>0$,

$$
 \prod_{\substack{r_0<r\le N\\\mathrm{ordinary\ steps}}}
       (2C_{J_r}+1)\le C_\eta M^\eta .
$$

Indeed the pre-ratio factors for this very linear estimate obey
$C_i\le L(i)^{1/i}$ at late indices $i$ by Paired and Number.
Also $L(i)\to\infty$ by Ratios (1). Thus for each $\eta$
the factors are at most $L(i)^\eta$ from a fixed index on.
There is no change of the trajectory for a new word length.
Use the resulting bound
$C_\eta y^C M^\eta(m_{r_0}/M)^3$ in the parity weight of
Parity (4), scaling down by the required fixed power of $y$.
The deletion error of Cuts (3) is smaller than every fixed power
of $a$ with the same inspection weights. The desired coefficient
uses the full parity weight in exactly one of the complementary
readings for each odd group. Taking square roots and absorbing
$m_{r_0}^{3p/2}$ and the separate subexponential costs as in
Parity §3 proves (1).

## 2. Grouping the forced positions

Expand Raw (1)–(2) in the order of Paths. Fix a nonempty list
of cubic occurrences that have at least two direct equation hits,
and the actual assignment of elementary labels to their slots.
All other occurrences have at most one. Call the two or three
equation hits on each listed cubic its distinguished paths.
An ordinary hit on a remaining slot of that cubic, if present,
is **not** distinguished. Use the actual ordered coefficients,
including the two placements of the derivative of the massless
half-overlap and the common root test when present.

Take the chains through $\lceil y^2\rceil$ blocks as in Integration
§2 and Hits §2. All distinguished sites at one occurrence, and
its possible residual slot, are within $C(1+y)^2$ bonds of its
physical root. Fix the root and relative offsets, charging the
absolute grouped kernel bounds. Count the root once with at most
$(d/a)^4$ choices. With the coefficient of that physical row
already included, the powers of $a$ are

$$
 \begin{array}{c|c|c}
   \text{distinguished paths per root} &
       \text{before summing the root} & \text{after summing the root}\\ \hline
     2& 3-1/2=5/2&-3/2\\
     3& 9/2-1/2=4&0
 \end{array}                                                       \tag{2}
$$

up to the losses of Paths §2. The fine entries before the half
powers are bounded by $Ca^2$. At three hits the actual absolute
bound per root summed over offsets is $Ca^4\beta_N^{-1/2}$ by
Triple (2)–(5), where $\beta_N$ is the bare inverse coupling.
The full-root and restricted estimates below that only seek a
positive power of $a$ can also use the weaker second line of (2).

Fix all scalar and gauge positions. For the remaining unpaired
paths apply the end test of Paths §2, including all distinguished
paths in the list of fixed targets. Each such target has at most
$C(1+y)^Ca^{-1/4}$ available ends. The free-stretch errors permit
the expansion of every root and slot first. A physical hit does
not supply an additional witness. Use the component partition of
Paths §3 with all the terminals, including the distinguished ones,
and all the supports. Separate the actual witness graph from this
partition. A directed cycle is considered only among the remaining
unpaired paths. Leaves of that graph can point to distinguished
paths in any component.

## 3. Remaining components

In a component without a listed cubic, Paths §§3–4 give a power
at least $1/4$ if it contains a remaining terminal. A component
containing no terminals uses no physical half power. In one
containing a listed cubic its single physical cost has already
been paid in (2). Every remaining terminal has cost at least
$5/2$ in spacing powers before counting. Indeed a direct equation
hit would be distinguished, and there is no second physical support
in this component. The following are lower bounds on the additional
powers by Cycles (1), including when a macroscopic cycle visits
several components.

* A leaf or a vertex of a macroscopic cycle gives $5/2-1/4=9/4$.
* A small cycle of length $s\ge3$ gives
  $5s/2-4-(s-1)/4=(9s-15)/4\ge3$.
* A small two-cycle gives $3/4$, increased by at least $3/2$
  if it contains an exterior multiplication.

Consequently the three-hit component has positive power whenever
a remaining terminal occurs there. For the two-hit component,
the only cases not already giving at least $1/4$ are $r=0,1,2$
small two-cycles consisting exclusively of ordinary terminals
and no other remaining terminals. If $l$ of these terminals hit
the residual physical slot, the number of remaining prescribed
centered coordinates in the component is

$$
                 (1-l)+(2r-l)=1+2r-2l.                           \tag{3}
$$

It is positive and odd. Include the entire group in (1).
The component therefore leaves $3r/4$ before small losses.
This gain is used also at $r=0$, where the residual slot
precisely pays the first line of (2). The positive distances
between components and from the other physical supports persist
on the retained chain offsets. They do not require any separation
of the members of (3) from one another.

We conclude that, on the full observed space,

$$
 \boxed{\displaystyle
 \|\text{sum with any further unpaired path
          beside the distinguished paths}\|_{\rm TV}\le C a^{1/5}.} \tag{4}
$$

The finitely many assignments and total small losses fit in
$1/4-1/5$. This includes a third ordinary direct hit following
two equation hits. A given coefficient is counted once by
specifying the **whole** list of multiply hit occurrences.
The signs have not been changed. With no further unpaired path
all other elementary labels are in scalar pairs.

## 4. Exceptional sets on the residual sum

Suppose now that only the distinguished paths remain unpaired.
Fix the relative offsets of their slots. The support gaps separate
all residual centered letters from each other and from the
untouched physical rows. By (1)–(2), the sum on any prescribed
subset of root tuples of fraction at most $v$ has norm at most

$$
                     C_\epsilon v M^\epsilon                    \tag{5}
$$

plus errors smaller than every fixed power of $a$. Fractions
use the full $(d/a)^4$ per root, including for a restricted
physical profile. For this bound one may fix all but one root
and use the corresponding uniform conditional fraction in the
remaining root. One need not have the same exceptional set at
different offsets. The grouped bounds used here are summable
majorants uniform in the roots by Hits §2 and Triple (3).
The scalar weights at fixed path widths have bounded absolute
sums by Nested §2. A mixed pair or a joint birth has individual
weight at most $Ca^4$ times its bounded width factor. Thus
(5) also applies to an exceptional fraction in such a scalar
position after fixing the other sites. An ordinary fine half
form gives an extra $a$ and may be discarded in this residual
sum at cost $C_\epsilon a^{1-\epsilon}$.

A fixed polynomial number of choices in $y$ fits (4)–(5) with
smaller intermediate losses. Estimate (5) alone does not imply
decay on the full set of placements. One needs the signed
integration there.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
