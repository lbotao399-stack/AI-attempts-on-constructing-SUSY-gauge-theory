# Replacing the upper transports in a product of moving matrix entries

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C14.1, C18 and D01. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Keep [the original law (1)](overlap_thermal_probe_target_dec24.md),
[the conditional experiment (2)–(4)](overlap_thermal_probe_passage_dec24.md)
at **409b75472323b706aff2cdb62360bde6af79547f**.
Write $L=\lceil\beta\ell^2\rceil$.

Consider a list $W'$ of $n$ straight link products on
disjoint fine bonds of lengths from $L+2$ through $N$.
In each select $L$ consecutive bonds. These will be called
the selected intervals. Their spin signs, if needed, are
deterministic and are applied separately. For the upper
transports we allow the following uses of this array.

* An entry has the form $\langle v,Yw\rangle$. Both columns
  have norm at most one for every completion of the links.
  On each site use fixed data with unitary transport by
  a prescribed word in the array and in remaining bonds.
  Outside uses of a **whole** array variable the word must
  avoid every selected interval. One can instead use any
  fixed group elements in any of the upper positions.
  The lower parts can vary from site to site.
* When the remaining array variables are evaluated on
  the original bonds, each word uses at most $q$ transverse
  lines in axial bonds in the slab of any one selected
  interval. This also holds if some variables are replaced
  by fixed elements, since that can only remove bond uses.
  A slab here has just the $L$ specified axial coordinates.
* Use $Y=1,T,\operatorname{Re}T,\operatorname{Im}T$ or
  their adjoints, allowing different heights in the range of
  passage (1). Include $mD_m^{-1}$ and its adjoint on the
  range (5) there. Use at most two entries or their conjugates
  in a product $F$, always with **one** original mass for the
  measure. The matrices themselves are always at the original
  field. A fixed unitary spin multiplier on either side can
  be put on the corresponding column.

For $g$ an independent array of $n$ probability Haar elements
of $\mathrm{SU}(2)$ write $F(g;U)$ for replacement of the array
only in the specified upper positions. Then
$$
 \boxed{\displaystyle
 \left|\mathbb E_m F(W';U)-
                  \mathbb E_m\int F(g;U)\,dg\right|
        \le C_B n(1+q)\ell^{20}\beta^{-1/16}.}                     \tag{1}
$$
In particular the cost has no factor for the number of lower
cells in one column. This estimate can also include an arbitrary
measurable multiplier of the upper array bounded by one,
with $q+n$ in place of $q$. It is enough that the permitted
forms of the columns and the multiplier hold after conditioning
on any extra independent random elements.

## 1. Two probes at the same field

Telescope in the array slots, keeping all earlier independent
Haar draws fixed. Fix the next selected interval, and use
the free lines $X$ and exterior $W$ of the conditional experiment
in its axial slab. Split each matrix into the Hermitian choices
there, absorbing constant spin factors. This gives a bounded
number of terms with bounded coefficients also at (5).

Conditional on the field draw two independent complex Gaussian
columns $z_1,z_2$ with covariances $2\,1+Y_1$ and $2\,1+Y_2$
for the two Hermitian choices. Omit unused probes. In passage
(2), use the two conditional Gaussian laws together. In the
comparison with a second field the divergence of their product
is the sum of the individual divergences because each law is
a probability at that field. The same slab bound follows
with a factor at most two. Joint covariance under signed
translations holds with both probes, so the integrated
single-line divergence in passage (3) is still bounded by
$C_B\ell^{40}\beta^{-1/8}$.

Represent the two entries by the product of their estimators
$$
    \langle v,z_i\rangle\langle z_i,w\rangle-2\langle v,w\rangle ,
$$
taking conjugates when indicated. This works also for entries
with shared sites and identical matrices because the probes
are independent conditionally. In each completion by pure
bonds sample the original field, then the probes, then the
replacements independently of those probes given that field.
For fixed original and replacement links each factor has
second absolute moment at most an absolute constant, as in
passage §2. The second absolute moment of the product has
the same type of bound by conditional independence. No
dimension factor occurs.

## 2. One selected interval

Apply the same two experiments of passage §2 with a random
subset of the other free lines. Expand by at most four sites.
At most $4q$ line inclusion indicators enter each term,
plus at most $n$ if a multiplier is used. Indeed each straight
array product uses at most one such line, including a winding.
Even an arbitrary measurable function of those products then
uses only these indicators. Its expectation over them is a
polynomial of degree at most their number. Thus the endpoint
bound of passage (4) costs at most
$$
                  C_B(1+4q+n)\ell^{20}\beta^{-1/16}
$$
with the $n$ omitted in the absence of the multiplier.
This compares the actual integral to resampling only the
selected interval from its pure conditional, leaving both
matrices at the original field after integrating the probes.

The other factors of the designated straight product may
depend on the original field and are unchanged. No other
use of the resampled bonds occurs except through this whole
product, which can occur any number of times. Off a set
of original probability $C/\beta$ at least $L/2$ bonds are
good by passage §3. The pure conditional product on the
interval is within
$C\beta^{3/4}\exp[-c(L/2-1)/\beta]$ of probability Haar
in variation by [straight products (2)](overlap_straight_grid_dec22.md),
blob **e9d4e6e78cc72e85cda82244e4c20c289faf3ce4**.
Integrate the probes first, then use this estimate on the
bounded function of that one product. Its outer factors
are absorbed by Haar invariance. The bad case costs at most
twice its probability. This finishes one replacement, hence
(1). In particular two uses of one variable are never replaced
by different draws.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
