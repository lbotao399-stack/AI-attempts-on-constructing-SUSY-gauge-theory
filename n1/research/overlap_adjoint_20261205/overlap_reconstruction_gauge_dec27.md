# Haar averaging with an increasing number of auxiliary letters

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E07.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 27 December 2026 UTC.
Input main **39c19ddedf180105a3d7aa770bd7a7f7a1dfe9a5**.

Use the selected massless SU(2) adjoint Majorana half-overlap,
periodic gauge, four antiperiodic spin axes, fixed smooth collar,
trivial imposed center and zero angle. Keep the positive exponent,
fixed orientation, all saturations and original single denominator.
Use the hypotheses of the cited adjoint estimates, including those of
[November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.

Use November §§7.1, 8.7.2, 10–12, 118–120, 126 and the common real trajectory of the following estimates.

* [Mixed](overlap_reconstruction_windows_dec27.md)
  **fa426851e80e9e05ddf72b0c772392007ab00435**.
* [Flags](overlap_reconstruction_flags_dec27.md)
  **20425d033cd506c5ce9755a855d68beb6de9c5d3**.
* [Block](overlap_reconstruction_tied_dec27.md)
  **044669d66363ac6297c56219124327b2c4d32600**.
* [Step](overlap_schedule_step_dec26.md)
  **6733e4b85872a5f19ef58c725d7b51242c4d2bd8**.
* [Retained](overlap_joint_schedule_variation_dec26.md)
  **12bdbf486f0432f8c14c37b4f4e2107536bf0b27**.
* [Local](overlap_joint_schedule_local_dec26.md)
  **b2fa9955f2a05b98345fa2e6112b989148dfae21**.
* [Cover](overlap_coincident_marks_cover_dec26.md)
  **87856cdc0193ef70861945142f15425da0555f2b**.
* [Sizes](overlap_division_local_dec24.md)
  **4eaabd8fabdb19f3d377fe7701b94e11e091efe7**.
* [Borel](overlap_spectrum_local_dec25.md)
  **af006d4f00404d74786b2e850dc0c08e95e4c1a1**.
* [Marks](overlap_order_marks_dec26.md)
  **8f15ec7cbb92f9f578b34d0b69d17cec24aed34b**.
* [Probes](overlap_coincident_marks_probes_dec26.md)
  **2d4b951246160c7775e13452f5ff34a7405d85ea**.
* [Groups](overlap_joint_schedule_passage_dec26.md)
  **38643b7d3b4d7afff33f193983795526fad3569c**.
* [Passage](overlap_microscopic_marks_passage_dec26.md)
  **a77fcfe5a7fd0940fa4e20453389234f87b0aa31**.
* [Moving](overlap_division_moving_dec24.md)
  **b5982635eb9b6684ffd25ef458cc7a617da4b343**.
* [Conditional](overlap_division_conditional_dec25.md)
  **4d84092270ce5f5e2ca81398c493a138155552e5**.
* [Bonds](overlap_division_bonds_dec24.md)
  **0157b76ac8630424d3350289350ca878c2e59a84**.
* [Line](overlap_coincident_marks_passage_dec26.md)
  **07ba6c3577f121e5e19d18a2696a878d1976f1ef**.
* [Fourier](overlap_division_fourier_dec25.md)
  **09baae0e88e4283b77593fab9511b444aa374ec3**.
* [Reading](overlap_division_variation_dec24.md)
  **f6e9d24b8419e44b639dad8bb11cff2326f6cebb**.
* [Widths](overlap_division_widths_dec25.md)
  **9bf16fb3d6a8b0ed05467a775553da470bc5698c**.


## 1. A bound before taking the measured image

Use $a=a_N$, $m_s=a_0/a_s$, $M=m_N$, $H_s=M/m_s$,
$y=x_N=x+(11/(3\pi^2))\log M$ and the other units
of Mixed. Fix the physical period $d$ and output
level $t$ there. Consider an intermediate level
$t<s<N$ with
$$
                     H_s\ge M^{1/2}.
$$
Take $k\le 2y^{1/20}$ arbitrary prescribed centered
coordinates at $s$, forming the ordered list $J$.
Let $T_{J,t}$ be their output vector under the
composed substitution to $t$, on the actual history
from $N$, with **all** the output slots. In particular
the input ket at $s$ has not been averaged.
Use the original integration $d\mu$ and denominator
$\mathcal Z$.

Take a product $W$ as in Passage §1 on a monotone
lift or straight interval, with a stretch used
once of length at least $\lceil y^{4/3}\rceil$.
Denote the complementary data of Passage by $D$,
with the selection in §3 below. For $dg$ probability
Haar measure, writing $d\rho=\mathcal Z^{-1}T_{J,t}\,d\mu$,
we prove
$$
 \boxed{\displaystyle
   \|(W,D)_*\rho-dg\otimes D_*\rho\|_{\rm TV}
                            \le C_{t,d}e^{-c y^{1/5}\log y}.}       \tag{1}
$$
An arbitrary further observation of $D$ is allowed.
The proof does not require any bond to be outside
the support of the substitution to $s$.

For a gauge average $Y$ of Widths (1) at a width
$h\le y^B$ in fine units, $B>0$ fixed, use the
actual unmarked vacuum mean $m=\mathbb E_0Y$.
Allow arbitrary bounded Borel singlets on its
fixed stencil at that resolution, with uniform
bound one, and arbitrary numerical site weights
in place of the sampled profile with absolute
values at most one. We also allow a bounded
Borel invariant on a fixed microscopic
stencil with this averaging rule at $h=1$.
Then
$$
 \boxed{\displaystyle
    \mathcal Z^{-1}\int |Y-m|\,\|T_{J,t}\|\,d\mu
                           \le C_{t,d}e^{-c y^{1/5}\log y}.}        \tag{2}
$$
Here and below constants may depend on $B$ and
fixed stencil bounds. Unlike (1), (2) is on
the full original measure with the modulus
inside the integral. Both assertions include
$J$ empty. We will use (2) also for ordered
adjoints at $s$.

## 2. Separated microscopic probes with the extra list

Use the allowed fine probes of Probes (1), with
$H=\lceil\sqrt y\rceil$ for their separation,
$R=\lceil y^{1/32}\rceil$ for the length cap,
$\varepsilon=10^{-9}$, $\theta=3-2\varepsilon$
and $\lambda=3-\varepsilon$. Use at most
$C_* y^{1/5}$ groups of bounded size containing
$n$ fine coordinates $I$ and $q$ prescribed
events in total, with at most a fixed further
list as there. Write $\mathcal B$ for these
events. The bound we need for the additional
list at $s$ is
$$
 \begin{split}
 \mathcal Z^{-1}\int {\bf1}_{\mathcal B}
                   \|T_{J;I,t}\|\,d\mu
 &\le C_{t,d} \exp\{C(1+k)\log y-qS_N^{3/2}\}\\
 &\quad{}\cdot\prod_{\substack{i\in I\\\mathrm{coordinates}}}
          C y^{\varepsilon/2}M_{N-l_i,N}^{-\theta/2} .              \tag{3}
 \end{split}
$$
Here $S_N=\exp((\log\log y)^2)$, $l_i$ is the
permitted length of Probes and $M_{j,l}=a_j/a_l$.
For arbitrary positions, no events and lengths
zero a bound is
$$
         C_{t,d}\exp\{C(1+k+n)\log(2+y+k+n)\}.                      \tag{4}
$$
The estimates use constants per fine coordinate
independent of $k$.

To see this, apply the two positive readings
of Mixed §2 to the fine coordinates and the
rows of $B_s$ for $J$, with $B_s$ the actual
composed column from $N$ including the waves.
Use independent color sums in each selected
pair. Until $s$, use the increasing radii of
Probes §4 with physical list empty. The cap
$R$ was reached before $s$ since $H_s\ge M^{1/2}$.
The extraction rule of Retained (5)–(6) has
paid the final radii on every earlier scalar.
The scalar cost summed over steps is at most
$C(n+q)$. The **remaining** increments at $s$
have total cost at most
$$
                C(n+q) R^\theta H_s^{-\lambda}
                                                       \le M^{-1}
$$
at the final radii. This follows by summing
Retained (5) over the distinguished fine label,
now with ratio $H_s$. For an event take length
zero, retaining its event radius. Any early
gain for a long coordinate was used only at
its own step, as in Probes. For (4) use the
decreased radii there throughout.

Now insert one paired variable for each selected
coordinate of $J$, with radius $y^{-8}$, keeping
the other final radii. The first push with these
variables is Sites as used in Flags §4, or
Retained §2 with zero lengths, at level $s$.
For specificity, each raw pair costs $C h_s^2$
before its radius, with $h_s$ the slot weight.
In the bounded-order norms the required step
polynomials and $h_s^2$ together cost at most
$C y$ after delay. This follows from Step
(3)–(4) uniformly for $x_s\le y$. On each
nonzero sublist the distinct raw slots at a
site have multiplicity at most the exterior
dimension. Terms that repeat a signed coordinate
in this centered list are identically zero
before applying the Wick rule. Root at a raw
pair or an older increment in the sums of
Sizes §2. The other marked hits are bounded
by the total incoming sum at the scaled radii.
The one-step sums with at least two occurrences
therefore have ratio at most $1/2$ as in Flags
(5). This gives total cost at most $y^{-4}$
after the step, apart from old scalars.
One can also obtain this bound by differentiating
once in a specified raw pair and summing its
choice, with the remaining scaled sums undisturbed.
In particular there is no restriction on the
separation among the members of $J$.

Through $t$ use Flags (5) without inspection.
Restoration, with the earlier scalar exponent,
costs at most $C_{t,d}\exp(C(n+q))$ before
undoing the radii. The complete-line norm is
only that of the fixed output at $t$. Undo the
radii, apply Cauchy–Schwarz on $\mathcal B$,
and sum the $2^{n+k}$ selections. Absorb the
constant per event and its polynomial into
the second event reserve of Probes. This proves
(3) and (4). These estimates use no inverse
of the fine or intermediate state.


## 3. Bond derivatives and the Haar norm

Apply one unit left derivative in each of $b$
microscopic bonds, at mutual distance at least
$10H$ and with the same separation from $q$
events as in Line §2. Assume
$b+q\le C_* y^{1/5}$. Hold fixed the auxiliary
fields, choices and later draws in Conditional.
Writing $\partial_{\rm list}$ for this operation,
we have
$$
 \mathcal Z^{-1}\int{\bf1}_{\mathcal B}
                 \|\partial_{\rm list} T_{J,t}\|\,d\mu
     \le C_{t,d}\exp\{C(1+k)\log y\}
                           y^{-b/16}e^{-q S_N^{3/2}/2}.              \tag{5}
$$

Indeed the extra $k$ coordinates in this formula
are rows of $B_s$, beside those of $B_t$.
Apply Retained (7)–(8) on the interval ending at
$s$. For an original column and for a derivative
summed over its fine input positions the bounds
in counting one-norm are at most
$$
                 C_{t,d} H_s^{-5/2+1/10}\le C_{t,d} M^{-6/5}.
$$
For the derivative the first-step constant and
missing ratio at $N$ grow more slowly than any
fixed positive power of $y$ after delay. Use
half the loss $1/10$ on the waves and the other
half here, since $H_s\ge M^{1/2}$. The same
estimate holds at $t$. No two of the derivatives
can hit the same matrix entry because only
the first column depends on the fine links
at these fixed arguments.

Use the differentiated undivided polynomial of
Line §§2–3. A derivative on a row of $B_s$
replaces that coordinate by a fine coordinate
with the derivative coefficient. A fine contact
of a new letter with this row removes it with
the corresponding column of $B_s$. In the
local equation with a row of the truncated
inverse $G_R$ of Bonds (5), this last operation
costs at most a further $C R$ by its absolute
row sum. In each case there are at most $k$
choices for the hit. The remaining members of
$J$ still have their **whole** rows. Contacts
into $B_t$ and derivatives of it use the
ordered exterior multiplications of Moving §2.
Thus all terms with such a hit on either map
cost at most
$$
 C_{t,d} M^{-6/5}
     \exp\{C(1+k+b+q)\log(2+y+k+b+q)\}.
$$
To obtain this crude bound drop the events,
use (4) on the surviving coordinates, and
sum the absolute rows of the local inverses,
contour kernels and contacts as in Line (3).
The number of differentiated parts, their
orders and contraction assignments costs at
most a fixed power of $(1+k+2b)!$ times a
fixed exponential. No unhit member of $J$
has been summed by its absolute row sum.
The same estimate with $\exp(-c H)$ instead
of $M^{-6/5}$ holds for the other terms with
a nonsingleton differentiated part, a
discarded long endpoint or a crossing of
local equation boxes by Line (4). Both fit
within half of (5), since
$$
         (1+k+b+q)\log(2+y+k+b+q)+q S_N^{3/2}=o(H).
$$

On all the remaining terms use (3) on the
whole list. To spell out the local gain, the
near internal contraction on each good box
is the trace of Line §3, with the same
factor $1/2$ and the color trace of the
free term zero. The product of the length
gains on two surviving separated ends is
at most $(16K b_N L_N/R)^\theta$ by Probes
(1), with $K$ the separation constant there,
$b_N=\lceil(\log y)^2\rceil$ and $L_N=m_N/m_{N-1}$.
The other ends, including those in the
bad boxes, can use length zero. In passing
to the radial frame in a box preserve the
induced frames at $s,t$, or expand just the
new endpoints back in the original frames
before (3). The cost per bond including the
bad-box choice is consequently at most
$$
 C_{t,d} y^{2\varepsilon}
   \left((16K b_N L_N/R)^\theta+R^3 S_N y^{-1/2}
                +e^{-cR}+R^4e^{-S_N^{3/2}}\right)
                             \le \tfrac12 y^{-1/16}.
$$
The single factor for $J$ in (3) is untouched.
This proves (5), also for $b=0$ by (3).

Take $b'=\lceil y^{1/5}\rceil$ segments of
Groups §3, each using
$\lceil C_1\beta_{\rm bare}\log\beta_{\rm bare}\rceil$
bonds at the prescribed spacing $d_L$. Also
take eight lists of $b'$ individual reserves
as in Passage §3. Leave gaps of $1000H$ between
segments and individual reserves. This fits
on the given stretch since the required length
is at most
$$
      C b' (H+C'_j y\log y)=o(y^{4/3})
$$
by Step at $j=J_N$. Only **one** derivative
or witnessed event per segment is needed
at a time. The constancy of the complement
and the separation hypotheses of (5) thus
hold for every choice. The successful
conditional means and derivative series
of Groups §3 give per segment the bound
$$
      y^{-1/8}+C'_j y^{-1/16}
             +C'_j y\log y\,e^{-S_N^{3/2}/2}
                                            \le y^{-1/32}.
$$
This uses the dimension-uniform quotient
of Passage §2. The prefactor depending on
$k$ in (5) is used once for the simultaneous
list. No derivative is taken of an observation
of $D$.

At each of the eight reserve lists retain
the factor $U_l$ of Passage §3, with the
successful smooth cutoffs in that list.
The total cost of the discarded part on
the two marginals is at most
$$
   C_{t,d}\exp\{C(1+k)\log y\}
                  (C'_j)^{b'} e^{-b'S_N^{3/2}/2}.
$$
For the retained part apply the eight integrations
by parts of Passage §4, including the cutoff
derivatives and the actual gauge likelihood.
On a nontrivial matrix coefficient of dimension
$n$ the norm of the measure on $D$ is at most
$$
 C_{t,d}\exp\{C(1+k)\log y\}
     \min\{y^{-b'/32},(C'_j b'y/n)^8\}.                             \tag{6}
$$
In fact (5) covers every subset of the eight
derivatives falling on the ket. The other
terms have the factor $C'_j y$ per derivative
on the successful chart and there are at most
$(b')^8$ reserve choices. The first estimate
in (6) uses the full reserve multiplier of
modulus at most one, with no expansion.

The variation sum has cost $n^3$ per dimension.
At $n_0=\lceil y^{b'/256}\rceil$ the two sums
after removing the prefactor in (6) are bounded by
$$
        C n_0^4 y^{-b'/32}
                 +C(C'_j b' y)^8 n_0^{-4}
                                  \le C y^{-b'/128}.
$$
Use the uniqueness on rectangles of Passage §4.
The reserve error and
$\exp(C(1+k)\log y)$ fit within (1) with
a smaller $c$. The argument allows any fixed
multiple of $y^{1/20}$ in the hypothesis on $k$.


## 4. Two short gauge readings before the extra list

Let $h<\lceil y^{4/3}\rceil$. At one site of
the average take the **unweighted** gauge
singlet $Y_o$ with supremum one, and use
its own unmarked vacuum mean $m_o$. At the
other site use the conjugate prescription.
Choose $r$ by the first attainment of
$H_r\ge M^{1/5}$ on moving down from $N$.
By Step,
$$
             M^{1/5}\le H_r\le M^{1/4},\qquad s<r .
$$
The following two estimates suffice.

**One site.** The total cost at $r$ of the
increments of $Y_o-m_o$ and its accumulated
scalar difference is at most $C M^{-1/2}$,
uniformly in the site. The costs of the
nonscalar increments use exponent two.

Indeed place the one gauge occurrence of
Borel §1 in the first integration, including
the connected paths of Widths §2. Use the
decreased cover exponent of Cover (2) on
the first $\lceil\log_2(2y^{2/5})\rceil$
steps. Its initial exponent is $y^{-2/5}$.
The stencil uses at most $C h$ fine edges
including the connecting paths at its
resolution, even if some products are used
more than once. The extra decision and
tree windows project with (11.7) as in
Cover (6). Explicitly the fine arguments
can be covered by $C(1+h/b_N)$ balls of
radius $b_N$ by cutting along each straight
line. The additional first-step calls about
any segment of $b_N$ sites cost a fixed-ratio
multiple of this cover count, since each
tree and chart range is bounded at that
ratio. There is no filling of a box of
side $h$. For a nonregular argument keep
the original seed and assignment. At a
regular argument retain its hard protector
as part of the occurrence as in Borel §1.
The decisions are made by the **same**
sector tests used in the unmarked expansion.
One must not pay an independent count of
subsets of the held links here.

More precisely a term of the first sum
of Cover §2 fixes its chosen seeds, tails
and calls. Given these tests, the added
list just queries the original raw links
on the tree slice. Its tree edges are fixed
and its regular non-tree arguments are
included in the one held set of November
(12.6). Frozen inputs retain their actual
values. The support used in the estimates
can contain all possible arguments, whether
queried on that realization or not. The
singlet condition cancels the slice frames.
Use the real normalized marginal on the
enlarged list. The Jacobian on returning
to this marginal cancels exactly as in
Borel §1, including shared arguments.
No derivative acts on the Borel function.
By Cover §3, through order six the density
and smooth protector estimates cost one
fixed polynomial in the total size, scales
and Gaussian norm, with the same moment
bound. This also follows from the bound
of Borel §1, item 4, applied to the actual
enlarged list. The seed and tail choices
are counted by the incident sums of Cover
(3)–(5), with their own gains. In particular
the product of the additional hard protectors
has modulus at most one, with at most six
factors differentiated. Its occurrence is
a single distinguished vertex in each sum.

Thus with $j=J_N$ the initial cost at the
required multiple of the small exponent
is bounded by
$$
      C'_j y^C \exp\{C'_j y^{-2/5}(1+h/b_N)\}.
$$
Use Cover (4)–(6) for the subsequent rooted
sums. There are no physical marks or raw
slots required here. The loss up to full
exponent two is at most
$(1+C y^C)^{1+\lceil\log_2(2y^{2/5})\rceil}$.
For every $\eta>0$ the product is at most
$C_\eta M^\eta$ because $4/3-2/5=14/15$
and $C'_j$ is below every fixed positive
power of $y$ eventually. The ratios omitted
in this segment have product at most
$C_\eta M^\eta$ as well. Use the linear
total-root estimate of Local §2 on the
remaining steps to $r$. The product of the
pre-ratio costs is bounded by
$C_\eta H_r^\eta$ by Step. The remaining
increment thus costs at most
$C_\eta M^\eta H_r^{-3+\eta}$, by using
smaller initial losses. Take $\eta=1/40$.
For the scalar, read this single occurrence
all the way to $t$ and take the empty
coordinate. It gives $m_o$ in vacuum units.
After $r$ the additional scalar contributions
sum by linear contraction, and the final
increment costs the fixed unmarked constant
times its total. Hence $m_o$ minus the
scalar accumulated through $r$ obeys the
same estimate. This proves the assertion,
including arbitrary means at the intermediate
shrinking widths.

**Two separated sites.** When the two sites
have periodic maximum distance at least $M^{1/2}$
in fine units, the total cost at $r$ of the
joint increments and newly extracted joint
scalar terms, including all previous joint
extractions, is at most $C e^{-y^2}$ at unit
radii. To verify this use **ordinary** weights
and radii $\exp(-y^P)$ for some sufficiently
large fixed integer $P$ in the two-site
calculation. The cost through the first push
is then below $y^{-6}$ even with the entire
enlarged boxes, by Borel §1 and the size
argument above, now allowing even an exponential
in a fixed power of $y$. Keep the two positions
on every joint term, including each new scalar
at its extraction. At every output $l\ge r$
a connected cover containing the two sites
has size at least
$$
           c(M^{1/2}/H_l-1)/b_l\ge c' M^{1/4}/b_N .
$$
Use Sizes (2) with output exponent four and
Flags (5) without inspections. Dropping to
exponent two pays both inverse radii and
the step sum. The numerical mean subtractions
are separate one-site scalars. Neither
this argument nor the one-site estimate
changed any actual array splits or tests,
so the pure one-label terms at $r$ are those
already estimated.

To apply this to a positive reading at $s$,
take a prescribed sublist of $J$ with the
corresponding partners. Denote its nonnegative
complete-line reading by $P_t$ as in Reading,
with the flags absent. One can enlarge to
the sum over the three colors independently
on each pair here. For the two centered gauge
labels the coefficient after the integrations
through $r$ consists of the joint terms and
products of two singleton increments or
scalar differences. To keep the original
packing, give the two gauge variables radii
$M^{1/4}$ at $r$. The total of their increments
and scalar differences is then at most
$C M^{-1/4}$ by the two estimates just proved.
Apply Flags (5) from $r$ to $s$, then §2 for
the paired insertions at $s$, with radii
$y^{-8}$. The other hits there are still
small. Restoration and undoing the radii
therefore give, for the color-summed reading,
$$
 \left|\mathcal Z^{-1}\int
      (Y_o-m_o)\overline{(Y_{o'}-m_{o'})}\,P_t\,d\mu\right|
        \le C_{t,d} M^{-1/2}\exp\{C(1+k)\log y\}.                  \tag{7}
$$
The color sum is made on the **whole**
square of the centered average before
applying (7) to its summands. We do not
assert domination of a signed covariance
by a larger signed covariance.


## 5. The actual gauge average

Write $Y-m$ as the sum of the centered
site entries with the weights of Widths
(1), including $(ah)^4$. The absolute total
of weights is bounded by $C_d$. At a fixed
site the weight sum of second sites within
$M^{1/2}$ is bounded by
$$
             C (ah)^4 (1+M^{1/2}/h)^4\le C_d M^{-2}.
$$
On these pairs use the value bounds and
the unweighted integral of the nonnegative
reading, at most $C_{t,d}\exp(C(1+k)\log y)$
by §2. The estimate follows for the entire
color sum by inserting its pairs as there.
For the short widths the other pairs have
(7).

For $h\ge\lceil y^{4/3}\rceil$ the stencils
of every remaining pair use disjoint edges
of the grid at that resolution. Use one
copy for repetitions of each edge **within**
a stencil. Each such product has its whole
straight stretch free of the other edges.
Apply (1) to the ordered list of at most
$2k$ centered coordinates at $s$ in each
reading. Test by the fixed complete-line
functional at $t$. The sign and color
count cost at most $C_{t,d}\exp(C k)$.
The replacement by independent Haar on
the distinct edges is successive on the
original remaining marginal. Its error in
this covariance is at most
$C_{t,d}e^{-c y^{1/5}\log y}$ since the
number of distinct edges is bounded by
the fixed stencil count. In the product
Haar calculation the two stencils are
independent. Each Haar expectation differs
from its $m_o$ by at most
$C_{t,d}e^{-c y^{1/5}\log y}$ by the same
operation on $J$ empty with empty output.
Thus the product of the centered means
times the unweighted reading also has the
stated bound. In particular discontinuous
stencil tests are allowed on this range.

The two estimates give, with or without
the enlargement by colors,
$$
 \mathcal Z^{-1}\int |Y-m|^2 P_t\,d\mu
                     \le C_{t,d} e^{-c y^{1/5}\log y}.
$$
Use the complementary readings in Mixed §2
before taking absolute values of any site
sum. In Cauchy–Schwarz put this square on
one factor and the unweighted reading on
the other. The $2^k$ assignments and the
square root of the unweighted integral cost
at most $C_{t,d}\exp(C(1+k)\log y)$ and
can be absorbed by decreasing $c$. This
proves (2). To include ordered canonical
adjoints at $s$, perform the deletions of
Mixed §3 with no microscopic letters.
The surviving adjoints give contracting
exterior multiplications. The at most
$2^k$ terms use (2) on the remaining
centered lists. The proof works throughout
with the original vacuum denominator even
on the saturated components.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
