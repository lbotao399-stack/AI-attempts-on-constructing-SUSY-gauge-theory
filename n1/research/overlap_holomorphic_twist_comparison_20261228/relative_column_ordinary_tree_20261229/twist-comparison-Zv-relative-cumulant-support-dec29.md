# Relative cumulant support reserve and two-step induction

Continuation of two-window comparison. Sources Short Lemma1
(10),(13), Lemma2 (17),(20)–(22); Marked §§1,3; Columns
(2),(3). Same original fixed finite labels, profiles and
signed support assignments. Conditional on common-read
strong flat column and relative singleton construction
of preceding notes.

## Local reserve

For the actual-vs-flat multilinear map at one step on a
fixed set of ordinary flat polynomial inputs p_i, the
proof of Short(22) can use any specified fixed output
cover reserve A in its estimate
 ||Δ T_{s,m}(p_i)||_{A}
      + |Δu_{s,m}(p_i)|_{A}
      ≤ g_q P_q^C Π_i||p_i||_κ                          (1)
on the common plateau, with per-root and total read
versions as in the marked proof. This statement concerns
actual-vs-flat **regular polynomial** input and retains
all attached flags, not arbitrary rough polynomials.

Why same reserve is available:
- Marked §1 explicitly fixes extra output exponents before
  choices, and §3 rooted estimate pays their fixed cost,
  including regular exclusions/forced assignments. Every
  unmarked weak factor or wave/change retains its one weak
  or compulsory gain in this estimate. Polynomial number
  of positions/anchor movements paid by reserve as original.
- Pure polynomial replacement/flat covariantization in
  Short (17),(20): actual support cover of output root,
  paths and label descendants is ≤C_r[1+ (D+Σ|ξ|+
  Σ kernel path lengths)/b_s] with fixed-roster number
  of slots when paths truncated. The actual guards
  around paths of length b_s contribute fixed C_r
  per path, not one factor per fine site. Thus e^{A n}
  costs at most e^{A C_r} times an exponential of
  rate A C_r/b_s on these lengths. Original delay
  takes b_s arbitrarily large after fixed κ and rates;
  this additional rate spends only a portion of
  spare 3κ/4 and kernel rate left by (20). Long
  coefficients/window differences retain original
  e^{-c_j b_s}; multiply by a fixed spare rate, still
  faster than g. In the actual forced tail use the
  original assigned read sets and gains, not this
  simple path bound in isolation.
- Each term retains all label descendant coordinates
  even when contracted or a scalar extracted (Short
  (18) root share and support rule; no joint local
  subtraction on disjoint supports). The weak comparison
  of actual and flat kernels does not remove a label's
  assigned support. Therefore output reserve may be
  spent on separation *after* taking the difference.
  This is why an undifferenced error from an unrelated
  graph cannot be used for (1).
- Common-read repair Ĉ adds exact weak compact
  representative; same support at every label and
  profile derivative, use linear/marked product norm
  of those compact rows as in companion proof. Do
  not equate scalar constants with zero.

If one of original Short(22) replacements is only proved
in unweighted total norm after summing disconnected
supports, the above argument needs that replacement's
actual rooted support bound; (1) is conditional on this
literal reserve verification. The original listed
Marked hypotheses and Short proof appear to provide
them termwise. No new assumption of independent windows.

## High levels

At s≥q+K0 the same descendant separation gives n≥4E_s
on every connected non-singleton term (Short Lemma1(b)).
Using output reserve A=4 or larger and norm with exponent2
gains e^{-8E_s}, also on weak comparison (1).
For actual one-start r_s(I)=||A_s^a(I)−A_s^f(I)||_2
(include |weak scalar|), difference of recursions:
- linear part T_a times r_{s+1};
- ΔT applied to flat polynomial;
- multilinear telescope with one r factor;
- ΔT_m on flat inputs.
Use ordinary and actual singleton bounds from weighted
normalized construction; weak singleton is g_qP_q^C
M_{q,s}^{c_w}. Each term of r recurrence has one weak
factor, and actual undifferenced bounds/ordinary strong
flat bounds ≤P_q^C M_{q,s}^{c_w} for singleton. For
non-singleton ordinary strong κ carries spare label
distance exp(−c M_{q,s}), and same actual cover gain.
Thus using (1) and previous Lemma1 proof, in induction
on subset size and downward s the high terms can be
bounded by g_q P_q^C e^{-E_s} (scalar total root sum
paid by another spare unit and M_{q,s}^4 count).
Enlarge K0 within O(loglog x), as permitted by Lemma1, so E_s≥C(log P_q+log M+K log L) on this region, hence all
fixed engineering powers are absorbed. No K' growth
of uncontrolled coefficients through the very fine
region.

For deep/shallow relative start difference of differences,
use algebra of two telescopes from preceding note.
At q+K0≤s≤q+K each term contains both one weak factor
and one start-difference factor with M_{s,t}^{−1/20}
≤L^{-K/20}; factors may be on same slot (relative
singleton) or different slots. ΔT computes one weak
on flat difference only, with same reserve. Thus
 g_q P_q^C e^{-E_s} L^{-K/20}.
Above q+K even absolute high connected error is o(g_q)
by original E_s with K=(loglog x)^5. Root support for
difference-of-differences is union of actual supports
with the same assigned descendant constraints, not
arbitrary projection process. Remaining K0 middle
steps cost at most P_q^{C K0}, exponents
log cost=O((loglog x)^4) ≪ K log L.
The relative error at q is g_q o(1), including the
explicit source coordinate factor L^{2 ε_j K} with ε_j→0
from companion low-roster rate. If stronger one-start
closeness at q needed rather than relative difference,
its middle cost g_q P_q^{C K0} K^C L^{2 ε_j K}.
Carry its log O((loglog x)^4)+o(K log L) explicitly,
not a generic x^{o(1)} bound.

## Low levels

For s<q use total norms. Linear actual and strong
flat single nonconstant block costs C_J L^{-w0}
with scalar transferred separately, w0≥3. On a
large same-plateau fixed roster choose a=C_J L^-3
≤L^{-29/10-1/20} exactly as Lemma1(c).
No L^4 child count in total root norm. Every nonlinear
m≥2 factor has at least two input decay factors;
local ΔT only on flat polynomial input has O(gP)
coefficient, times the same decay, and if lacking
a factor L^-w0 this costs one fixed L^{w0} absorbed
in P_q^C at the marked occurrence (not at every
ordinary step). Thus after dividing by
M_{s,q}^{-29/10}, a times next-level weight has
ratio a L^{29/10}≤L^-1/20.
A one-weak recurrence r'_s≤L^-1/20 r'_{s+1}+gP_q^C
gives r_s≤g_q exp(O((loglog x)^4)+o(K log L))M_{s,q}^{-29/10}; all subset
forcing terms preserve that gain because they have
at least two factors and fixed number partitions.
Scalar terms use same bound. For relative deep−shallow
difference include L^{-K/20} constant from q on
common plateau. Sum low weak tail s<q−K to q−K'
≤g_q exp(O((loglog x)^4)+o(K log L)) L^{-29K/10}=o(g_q), and beyond deep
boundary original absolute tail o(g_q). Actual/flat
close at low s bounded via recurrence, not assumed
flat parity alone.

Thus provided original reserve/type constants in (1),
synchronized column comparison, and exact physical
label identification including derivative receiver,
relative cumulative scalar comparison on two windows
has the asserted o(g_q) error. Pure flat odd scalar
vanishes per stage for parity-preserving ordinary
labels, so no need to know signed pure-gauge
first actions. What remains actual is literal
normalization/strong κ source verification and
the signed first spin-sensitive coefficient. No
proof by mere word count that arbitrary actual
charged sectors vanish.
