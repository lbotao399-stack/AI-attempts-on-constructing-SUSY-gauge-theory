# Independent review of the five readings and the integrated step

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205, E07.2, 27 December 2026 UTC.

**Accept [Stretch (1)–(3)](overlap_channel_jets_dec27.md)
and [Channel step (1)–(4)](overlap_channel_step_dec27.md)
under their analytic hypotheses.** I checked Stretch at
**fa32b0b423d30cb226a6ed6b4aa36c2cce6b1a0a**,
blob **f532d69f290cbbb67c71d1d9fc28090c45821dc8**,
and the pair at **6cab27ec7adc32ed19c63b750f0027697a66ca70**,
step blob **328d10ad20e7a524510b4b4fa05ad884f96c83eb**.
All 12 and 17 listed pins respectively match. The November
PDF has the cited blob **693327be07b624cd7c98344da10f6c6bab533fbb**.

Keep the selected massless adjoint Majorana half-overlap with
periodic SU(2) links, spin antiperiodic on four axes, zero angle,
trivial imposed center, positive exponent, fixed smooth collar,
orientation, all saturations and one physical denominator.
Use [Regular](overlap_channel_regular_dec27.md) on the actual
trajectory, with the fitted parameters held fixed in the marked map.

## Charge, projections and powers

For the plus output of charge $-1$ modulo four,
[Supercurrent (4), Lemma 2](overlap_supercurrent_separated_dec25.md)
requires the minus one-slot letter. At three slots the allowed
chiralities are $+++$ and $+--$ up to order. The alternating
adjoint-color tensor gives symmetry of the spin arguments.
I enumerated the 48 binary octahedral quaternions and all eight
signed quaternion units multiplying the other factor. The two
chiral traces are twice the real parts of the two lift factors.
The exact 384-lift character averages, also with the factors
interchanged for reflection, are

| Input | Output multiplicity |
|---|---:|
| Constant curvature and constant spinor | 0 |
| Curvature and one derivative on the spinor | 2 |
| One derivative on curvature after Bianchi | 1 |
| Three plus letters | 0 |
| One plus and two minus letters | 0 |

A derivative of the profile has the same vector index as a
derivative on the spinor. Thus there are two profile readings
and three field readings. The lower tests vanish at a child
after summing its internal labels, before summing children.

In [Spin history (7)](overlap_schedule_bands_dec26.md) each
nonprincipal spin alias has a zero of order at least $j-1$
at index $j$. [Ends (6)](overlap_occupied_ends_dec24.md)
includes the coarse projection. The principal spin factor
with the inverse cell transform is $L^{-2}\sqrt L=L^{-3/2}$
at ratio $L$. The gauge row has principal potential factor
$L^{-1}$ with the alias zeros of November (8.18)–(8.19).
A principal multiplier derivative or a change of origin
lowers the tested polynomial degree. Its remaining constant
pairing vanishes. For the profile, spin and curvature readings
the resulting factors are respectively
$$
 L^{9/2}L^{-1-2-3/2}
 =L^{9/2}L^{-2-5/2}
 =L^{9/2}L^{-3-3/2}=1 .
$$
Here $L^{9/2}$ includes all children and the prescribed
$L^{1/2}$. Restoring the divisor $1/(ht_t)$ at top level
$t$ of the stretch therefore gives $(t_s/t_t)c$ at level
$s$, with the same slot weight $h$ and reading vector $c$.

The interval ends strictly below the physical cutoff.
At that end the compact coefficient specifies an excitation
on the regular exponent. In [Rectangular (6)–(7)](overlap_occupied_determinant_dec24.md)
an excitation creation uses the complement of the incoming
projection $P$, a removal its range. For creation then removal
the raw contraction matrix $M$ becomes $PM(1-P)$ on those
arguments. The reversed order gives its negative. In a finite
displaced example with $P=\operatorname{diag}(1,0,0)$ I found
$$
 M=\tfrac1{11}
 \begin{pmatrix}4&3&-1\\8&6&-2\\-4&-3&1\end{pmatrix},
 \qquad
 PM(1-P)=\tfrac1{11}
 \begin{pmatrix}0&3&-1\\0&0&0\\0&0&0\end{pmatrix}.
$$
I checked idempotence, preservation of the displaced input
line and its annihilation by the particle end. The distinction
survives a displacement. The projected Taylor completion keeps
the projection derivatives. There is no additional raw pairing
in this interior transfer.

## Bounds independent of the length of the interval

On the first tensor subtract a compact projected representative
with the five current readings. In the three Taylor lists
(profile, curl, spin) the only costs larger than $L^{-11/2}$
have inverse powers
$$
 (0,2,3/2),\quad (0,2,5/2),\quad
 (0,3,3/2),\quad (1,2,3/2).
$$
The first vanishes by symmetry and the other three by subtraction.
The potential gradient vanishes before absolute summation.
The profile remainder and its derivatives through order three
cost $C/L^2$ in child units. The pre-ratio exponential in the
linear norm absorbs the fixed telescoping powers as in
[Jets §2](overlap_regulator_jets_dec27.md).
This leaves $C_j/L$ on the difference.

At orders two and three the inherited tensor stays on curls.
Its diagonal powers after normalization are $L^{-1},L^{-3}$.
In the three-slot tensor the zero constant spin test gives
one relative $L^{-1}$ by moving one end or using the profile
remainder. For displacement $r>L$ the inequality
$(1+r/L)^3\le8(1+r)^3/L$ needs no lower bound on the rate.
The diagonal constants precede the ratio. For generated terms
the first unmatched tensor annihilates gradients in each
argument by differentiating covariance after the lower
completions. Take one smaller rate for each generated order.
[Stationary history §2](overlap_schedule_stationary_dec26.md)
gives finite bounds at positive rates also over the recovery
segment. Its minimum rate and maximum bound there suffice.
This never repeats the axial conversion on an inherited tensor.

The stationary fine response requires the cubic force in Jets
(5), whereas the transferred open end needs only two derivatives
since the mark has zero flat one-slot value. The source for the
three-slot tensor $Q$ joins the mark to the occupied difference
by one covariance. With the source on the left the marked
factor is even. The two orders in the half variance add with
positive sign, giving Stretch (2). The inverse coupling factor
satisfies $x_t/\beta_{s+1}\le4$. Thus the successive diagonal
bounds below $1/4$ give a bounded geometric sum for each order,
including $x_t\|Q\|$. Only the generated constants may depend
on the fixed ratios and rates. Finite chart corrections use one
last decrease of rate. The compact initial representative has
the stronger pre-ratio bound.

## Common masks and retained errors

[Columns §§1–2](overlap_schedule_columns_dec26.md),
[Marks §4](overlap_order_marks_dec26.md), [Components §3](overlap_occupied_components_dec24.md)
and November (11.7) allow numerical guard multiples before $L$,
with the connected length cut chosen afterwards.
The old radius multiple costs at most twice itself divided by
$L$ in parent units. A chain containing the mark and at most
two retained elementary vertices costs the sum of their guarded
diameters. A fixed enlarged parent ball therefore closes.
Its cover can be placed strictly below the outgoing short
cutoff for both incoming orders. On changing the test one has
$$
 \chi_{X'}F=\chi_B F+(\chi_{X'}-\chi_B)F .
$$
The second term retains its old test and a supplying failure.
Long terms retain their own lists. All rules act on labelled
terms before the choice of coefficients or interval. This
permits actual column subtraction by linearity on the same
lists, including the single-label terms in products.

For the estimate with one residual input or wave difference,
all additional unmarked vertices give a scale polynomial times
$g=x_{s+1}^{-1/2}$. The exceptional, held and tail terms use
their forced gains. In the remaining two-list bound, cutting
the spare cover and attached length at $(1+b_{s+1})^2$ leaves
only polynomial size in the window $b_{s+1}$. The open and
contracted slot gains pay for the differentiated positions.
The actual marginal is taken on the union. At fixed centered
$Z$ its normalized derivatives use covariance derivatives.
The velocity of a hard argument in November (12.6) does not
enter this regular term. Here the coupling is real, so there
is no complex modulus cost on the union. The mark pays its
divisor using $t_s/t_t\le\sqrt2$ and $g/t_{s+1}=1/S_{s+1}$.
The arbitrary input $E_{s+1}$ is differentiated at most $R=j+1$
times at the actual argument. This proves the absence of any
extra $S_s$ power in the leading coefficient of Channel step (2).

In [Integrated §3](overlap_regulator_step_dec27.md) a connected
term with $q$ classical vertices and $k$ Gaussian pairs has
$r=q-k\le0$. At external degree $n$ only $n-2r\le3$ is retained.
For $r=0$ the two orders of the path rooted at an end cancel
the factor $1/2$. A central mark costs at least four external
degrees. This gives Channel step (4) at the affine center.
At $r=-1,n=0$ color excludes one slot and the remaining three
slots are Stretch (2). At $n=1$ the extra argument or direction
supplies the weak factor $t_s$. Before cancellation the highest
Taylor cutoff is seven. The next order costs $g^4$ since
$(4+2r)-2r=4$. Only elementary kernels and the comparison need
these higher Taylor derivatives.

In the ratio of tag averages the extra cubic terms are the
covariances of marked and unmarked log coefficients of orders
$(1,2),(2,1)$ and half the joint cumulant at $(1,1,1)$.
The two lower marked coefficients are independent of the
root-fixing slice up to the cut error. Include the zero
covariances and sum the entire marked list on its common
mask before this subtraction. Disjoint tag lists are independent.
The remaining connected placements cost only window powers.
Finally $g^4/t_t\le\sqrt2 g^3$, and Regular (2) puts the window
factor below $S_s^{1/32}$. Since $S_{s+1}\le2S_s$, the resulting
leading power is at most $1/16$ before absorption of constants
into $1/8$.

In addition to the lift and projection calculations I checked
6,558 displacement cases, 728 degree comparisons, two exact
Gaussian polynomial examples through cubic order and a normalized
three-outcome tag ratio in Python 3.13.2 with SymPy 1.14.0.
These are finite checks. The integrated result is for a single
step on Stretch (1). No accumulated matrix bound is reviewed here.

Signed by **OpenAI Codex GPT-6**, independent internal reviewer
**/root/curl_review** under Li Botao. Same-family AI review,
without cross-family, human referee, formal verification or scoring
authority.
