# Raw auxiliary fermions beside any number of microscopic supercurrents and bilinears

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E13.2, with E07.2 and E12.2 inputs.
Li Botao, operator. OpenAI Codex GPT-6 /root, 26 December 2026 UTC.
Input main **b62ef8e5cb30162575d963b79cdc50c22c298c0d**.

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
Use the exact transfer and shared conditional supports of
Proposition 118.6 and Lemma 118.7, pp. 954–955. We use the
following adjoint bounds conditionally on their analytic
inputs. The measured source list in this note contains
gauge arguments and auxiliary fermions.

* [Transport (1)–(5)](overlap_microscopic_marks_transport_dec26.md)
  **286cb32a18c186b232083936c10b49cb99eee797**.
* [Graph (1)–(4)](overlap_microscopic_marks_graph_dec26.md)
  **634e9b24acb79b9589793c1cc9b97306c9a27d8e**.
* [Step (1)–(5)](overlap_schedule_step_dec26.md)
  **6733e4b85872a5f19ef58c725d7b51242c4d2bd8**.
* [Products (1)–(12)](overlap_schedule_products_dec26.md)
  **6e9b4c707fe61b3e652d119cd70eb058fc749b41**.
* [Limits (1), (8)](overlap_schedule_limits_dec26.md)
  **6cb1cb6755310124994ad9b99596bf95b2c66336**.
* [Translations (5)–(6)](overlap_schedule_translations_dec26.md)
  **5f988c639db34254db83b538ce41e709b3d2a66e**.
* [Comparison (1)–(5) and §4](overlap_current_comparison_contacts_dec26.md)
  **4672fd94a4703353106bbe6690ebfc8e80f1a6c3**.
* [Line (5)–(8)](overlap_physical_current_line_dec26.md)
  **033ce6d20691f5d7dcf0cb69eda3142b63755f15**.
* [Joint §§1–5](overlap_joint_schedule_limits_dec26.md)
  **61cffc261002b5877ff8a6035100c614e8fbff8b**.
* [Sewing (2)](overlap_joint_schedule_sewing_dec26.md)
  **599d8226d8e7f5990d673531c3631825515b9c8b**.
* [Volume (1)–(3)](overlap_joint_schedule_volume_dec26.md)
  **48faa6d0fc2eb97759fbc6e3de2f1ade5411e5a2**.
* [Words (1)–(3)](overlap_occupied_words_dec24.md)
  **72170af7001bbbb355ebe1409d7f09eb4df5b1f1**.
* [Marked §§3–5](overlap_marked_identity_dec26.md)
  **42e7bd87deb31f5a72dc61563e70c0e81b69614a**.

## 1. Statement

Keep the massless adjoint SU(2) Majorana overlap theory of
Graph, with antiperiodic spin on each axis, periodic links,
trivial center background, all admitted components and
the common vacuum division. At **fixed** period $d$ retain
the auxiliary history $A$ at levels $s$ through zero, with
$s$ fixed. Take any fixed finite product of the thirty fields
of Comparison, the six bilinears and twenty-four curvature–gluino
components, with the full prescriptions of Products and
Translations. Put all of these marks at the microscopic
level $N$. Allow external derivatives by differentiation
of the profiles. Use the bounds on these profiles and on
reference vectors of Limits §2 after differentiation.
Include any number of the physical supercurrents of Line.
Coincidences and repeated fields are allowed.

At the same cutoff and in the same source order let
$\nu_{s,N}^{\rm raw}$ and $\nu_{s,N}$ denote the two
auxiliary measures of Graph §2 with respectively all
raw auxiliary terms of Transport (1) and its component
of degree zero in the second copy. Both use the same
centered physical polynomial and the same physical
subtractions. With $M_{r,N}=a_r/a_N$ for the indicated
mesh ratio, we prove
$$
   \boxed{\displaystyle
        \|\nu_{s,N}^{\rm raw}-\nu_{s,N}\|_{\rm TV}
                        \le C_{s,d}M_{0,N}^{-1/3} .}               \tag{1}
$$
Use the full Hilbert norm on the output coefficients,
before contraction with any bounded test on $A$.
The constant includes the fixed list and test bounds.
The same estimate holds on the enlarged variables
$(W,A)$ of Graph. In particular it holds after taking
coefficients of raw auxiliary fields on any finite list
of levels at or below $s$. We will use the resulting
equality with the mixed limit of Joint, with no claim of
this rate for the change to the retained start.

## 2. Marked arrays with at least one auxiliary contact

Use the external slots of Transport, keeping both
copies separate. Give each microscopic half form of
its §1 a distinct label when it occurs, restoring the
exponential divisors. This means one separate copy of
the **sum over sites** per occurrence. At fixed $s,d$
it suffices to use at most $12(d/a_s)^4$ external
slots, since higher degrees are zero after the final
exterior substitution. No convergence of an infinite
series is involved.

For an output array at level $r$ let $p$ count its external
slots. Use the per-root norm of Transport §2 and write
$D_r$ for the bound on a specified nonempty label set
at a specified $p$. Each $\zeta'$ degree can be followed
separately. At $p=0$ the array is exactly the compensated
physical connected array, prior to restoration of its
numerical scalars. When $p>0$ no scalar has been extracted.
Pure numerical subtractions with zero external degree
commute with each step and are dealt with only on
restoration. This keeps a large scalar from multiplying
one uncompensated term in an absolute bound.

The following are bounds at the initial step, before
the parent count. Suppress only fixed factors in the
word. Put $M=M_{0,N}$.

* For a bilinear singleton the per-site stencil cost
  at most $C M^{-1+1/20}$ follows from Products (6).
  For a curvature–gluino singleton it is at most
  $C M^{-1/2+1/20}$. In adding external slots use
  the same bounds. Indeed each replacement uses a
  fixed entry of $C^{-1}$ in the charge pairing and
  removes one ordinary slot of weight $h_N\ge1$.
  Here and below the constants denoted by $C$ in
  inequalities are numerical bounds. The actual
  bare clover and the initial failed-site estimate
  of Transport are unchanged. The weight-$7/2$
  stencil has one slot and the weight-three stencil
  two. In particular a singleton with two replacements
  must be a bilinear.
* By Comparison (1) the only multi-label nonscalar
  starting term in Products is a bilinear on two
  curvature–gluino labels. Its weight bound is
  $4-2(1/2)=3$. Its cost is at most $C M^{-1+1/20}$
  at either positive replacement count. Other
  field terms from the finite comparison can also
  be handled on their own sublists.
* The auxiliary half form alone has two external
  slots and its cost is bounded per root by a
  constant. It does not come with a small power
  of the spacing. It has no one-slot term.

For all $s\le r\le N$, the zero-degree arrays
with physical labels have a uniform per-root bound
by Products (6), since $w_I-4\le-1/2$ there.
This uses the renormalized array on the whole
physical sublist. In particular one need not
sum an absolute estimate on raw physical positions
over the entire lattice in the presence of a
new contact.

## 3. Summation with all shared input positions

For a fixed bound on the degree let $Q_N\ge2$ dominate
the constants of the initial estimate, the one-step
nonlinear factors of Transport (3) on the interval,
the bounded partition counts and every single ratio
to any of the finitely many powers needed below.
Include fixed-level exceptions and the constants on
physical sublists. We can take it so that
$$
                \lim_{N\to\infty}\frac{\log Q_N}{\log M}=0 .       \tag{2}
$$
Indeed Step (3)–(4) bounds their maximum by
$C\exp(C(1+\log\log x_N)^3)$, allowing the finite
earlier steps. Also $x_N=x+(11/(3\pi^2))\log M$.
Equation (2) will only be used for **fixed powers**
of this maximum.

For the linear maps, the child sum with Transport (2)
gives multipliers at most $C_j$ for one external
slot and $C_j L^{-1}$ for at least two, with
$L=L_{r+1}$, $j=J_{r+1}$. Include
$C_j\le L^{1/20}/2$ in the pre-ratio choices there.
For the levels where the list is covered use the
two comparison factors
$$
 R_r(1)=M^{-9/20} M_{r,N}^{1/20},\qquad
 R_r(p)=M_{r,N}^{-3/4}\quad(p\ge2).                               \tag{3}
$$
In each case the one-step multiplier times
$R_{r+1}(p)$ is at most $R_r(p)/2$. In the
second case this uses $-1+1/20\le -3/4$.
All factors in (3) are at most one. At the
initial level the bounds of §2 fit (3),
including the half form.

For a set of $k$ labels we claim, for some finite
$c_k$ independent of $N$ and $r$,
$$
                         D_r\le Q_N^{c_k}R_r(p),\quad p\ge1.       \tag{4}
$$
Proceed by increasing $k$ and then down the levels.
In each forcing of Transport (3) the parts use
proper subsets. The external counts add. For
$p=1$ precisely one part supplies $R_{r+1}(1)$.
For $p\ge2$ one part of degree at least two suffices
if present. Otherwise at least two parts supply
$R_{r+1}(1)$. At any level $l$,
$$
              R_l(1)^2=M^{-9/10}M_{l,N}^{1/10}
                  \le M_{l,N}^{-4/5}
                  \le M_{l,N}^{-3/4}.                             \tag{5}
$$
Thus the product of all the comparison factors at
$r+1$ is at most $R_{r+1}(p)$. The cost to change
it to $R_r(p)$ is at most $L^{3/4}$. This is a
one-step cost in the forcing only. Equations (2)
and (3) of Transport give a sum of forcings at most
$Q_N^{c_k}R_r(p)/2$ after choosing $c_k$ sufficiently
larger than the maximum of the sums of the already
fixed exponents on the parts. The other half covers
the linear term. This proves (4). At a bounded
number of earlier indices the ratio and all
linear costs are fixed. One may multiply (4)
by the product of the maxima of one and twice
the weighted linear bound at just those steps,
and absorb this fixed product in the exponent
at the next label count. There is no product
of the $Q_N$ over all the linear steps.

All restorations in this induction are on actual
supports. A marked occurrence containing both an
ordinary and an external slot uses the per-root
estimate on that occurrence. Occurrences meeting
other input supports in the same cell use the
nonlinear bound there. Separate terms in the
final exponential have distinct label sets even
when their sites are the same. The estimate does
not discard a mixed contraction by separating
the birth positions.

## 4. Restoration of the coefficient

At the observing level $s$, for fixed $d,s$,
(3) is bounded by $C_s M^{-2/5}$ in both cases,
since $M_{s,N}=M/M_{0,s}$. Restore the full
physical coefficient as in Limits (1). The
external degree zero part includes precisely
the prescribed pure field arrays and all the
numerical subtractions of Products §4, including
those still pending on the finitely many steps
below $s$. Their combined numerical terms at
$s$ are bounded by the summable scalar estimates
there. Multiply by the **same** translation
correction on the original physical sources
as for the pure physical word. Its bounded
coefficients at fixed degree act on all
complementary sublists, with no logarithm
of a new joint observable.

Each coefficient of positive external degree
has at least one factor bounded by (4) at $s$,
also when that factor is an exceptional entry.
All other factors are bounded by (4) or the
zero-degree bounds. At fixed $s,d$ the anchor
counts and the dimensions are fixed. For the
remaining unmarked terms use exactly the
absolute sum and normalized density bound of
Limits (1) before applying the output bra.
Inserting a finite list of marked factors
requires only their absolute sums. The allowed
packing products are a sublist of the independent
positive majorant after bounding the factors
and retaining their flags. Thus the density in
the two copies at every positive second degree
is bounded in variation by
$$
                      C_{s,d} Q_N^{c}M^{-2/5}
                              \le C'_{s,d}M^{-1/3}
$$
for fixed $c$, by (2) with allowance $1/15$.
The last identification in Transport §1 and
all later fixed substitutions are bounded maps.
The history kernels below $s$ have mass one,
and the units of the fixed auxiliary labels
do not depend on $N$. The remaining zero degree
is exactly the centered marginal. This proves (1).
One can likewise keep raw and centered auxiliary
slots in the same word. To fix the convention, take
their independent sources $\zeta_{\rm r},\zeta_{\rm c}$
on the output at $s$. Subtract the self contact of
the **combined** centered list of physical and
centered auxiliary slots. Relative to Transport (1)
use $\zeta_{\rm r}+\zeta_{\rm c}$ in the occupied
factor. Use separate primed copies of both and put
$u=B_s^T\zeta'_{\rm r}$, $v=B_s^T\zeta'_{\rm c}$.
The exponential is now
$$
       \exp\!\left(\theta^TC^{-1}u+
                           v^TC^{-1}u+\tfrac12u^TC^{-1}u\right).
$$
Indeed the full half form on $\theta+u+v$ minus
that on $\theta+v$ gives exactly these three terms.
In particular the centered–raw pairing survives.
The two quadratic inputs at the microscopic level
have the same two-slot bound. Each substitution
preserves the species and all estimates use their
total external count. Here one may truncate at
$2\cdot12(d/a_s)^4$ before reading the two lists,
even with the same row in both. At the end identify
each primed copy with its respective source. This
proves the same estimate against the all-centered
comparison.

Apply Graph (1) independently to the raw and
centered words and subtract. Tensoring their
marginal difference by $W_*H$ preserves its
variation, while the other two errors have
any fixed power of $a_N$. This proves (1)
on the measured graph. In particular no test
reading measured links has been inserted
into the connected array estimates.

## 5. The common physical prescription

On fixed measured graphs, Graph §4 and (1) give
the same limits as Joint for the raw auxiliary
words with microscopic physical marks. Indeed
Graph handles the centered marginal and Sewing
uses the same marginal up to its comparison
error. In the retained prescription the effect
of the raw auxiliary terms has zero limit by
the estimate of Joint on the full coefficient.
Thus this conclusion keeps the actual raw
contractions at $N$, including their order
relative to all previously inserted slots.
The two definitions are not equal at a finite
cutoff. The comparison also applies to all
gauge derivatives at zero block source in
Graph §4.

Use Comparison §4 on every physical sublist.
It makes a finite number of substitutions by
bilinears on the coincident pairs, singleton
changes and scalar contacts. Use the limiting coefficients of Comparison §4
for these substitutions. Equivalently its normal
coefficients stay bounded and the terms of positive
tangential order tend to zero after testing, even
though their untested coefficients may have
polynomial growth. For that version apply (1)
after the numerical scalar tests of Comparison (5),
with the increased profile orders there. For the
fixed limiting changes apply (1) on the changed
lists with the indicated profile derivatives. Thus Line's
physically normalized currents have the same
products here as in that joint limit. Volume
then applies on its lifted local tests.
There is no exchange of the order of the
two limits and no new sectorwise division.

The proof uses the weight restriction in §2.
For higher independent generators, (1) does
not follow from the same exponent calculation.
Nor does this argument put a measured ternary
fermion row through a different auxiliary
column. A block field in Marked §4, the
associated exchange at nonzero block source
and the general current-current Ward contact
still need their own proofs.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
