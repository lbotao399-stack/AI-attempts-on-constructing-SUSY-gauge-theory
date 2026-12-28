# The measured comparison after the local contact subtractions

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E07.2, E08.2, E10.2 and E12.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 28 December 2026 UTC.
Input **872b0f5a5e1105ba415976f30bc4d2fbeddfc523**.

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

* [Transported (1)–(4)](overlap_local_transported_dec28.md)
  **ef06d7ab614f1104b8ceb37e93e42dcb9bf0f373**.
* [Inverse §§1–4](overlap_local_contact_inverse_dec28.md)
  **28e779ee52c51cc72137d4a8a29db88c6a46b362**.
* [Equation §§1–2](overlap_local_equation_rows_dec28.md)
  **2ec96b8f9eaacf4e85450352b81b3383e5bb5265**.
* [Pairs §§1–5](overlap_local_pairs_dec28.md)
  **5ef2d39173643b9b93c1ed3a5336e2309d5cf2f3**.
* [Raw (1)–(4)](overlap_breaking_multiple_contacts_dec28.md)
  **0fc03bbe0142dbaa54a6c0993bfe3b3cc686099c**.
* [Local cubic §§1–4](overlap_local_cubic_rows_dec28.md)
  **79cf508da1577186b163aab2caf39d550ecbc2d9**.
* [Local triples (1)–(3)](overlap_local_triples_dec28.md)
  **f614de4fa1322d8fe9cbab3db4d566ae9cb9e1ae**.
* [Contacts (1)–(2)](overlap_cubic_contacts_dec28.md)
  **40131377a7273332bb1858c04c5c6b6e4044d1d0**.
* [Rays §§1–3](overlap_breaking_rays_contacts_dec28.md)
  **f49dbe7b9e69e638c3c9f44890d7ba02c853df76**.
* [Projection §§1–6](overlap_cubic_projection_dec28.md)
  **4c37fdd332e5340d13ac04b75fa64ee323406e7e**.
* [Count (1)–(5)](overlap_cubic_count_dec28.md)
  **754ab821fb82ba63845a55dbcbf29566f809fd5d**.
* [Passage (1), (4), (7)](overlap_cubic_passage_dec28.md)
  **af52ab3b401a56e53af33e5457dde214489bd8ca**.
* [Short (1)–(4), §5](overlap_cubic_short_dec28.md)
  **e44c2132bbd31df088fb26b9d04b30f0141cb7b9**.
* [Orbit (1)–(3)](overlap_cubic_orbit_dec28.md)
  **b17b16feab336ea2023bc5fdf9f78f0fa0f3100e**.
* [Table (1), §4](overlap_joint_schedule_table_dec26.md)
  **e740066ac9bbe1c41b68ec70286c9397fefc5486**.
* [Moments (2)](overlap_spectrum_moments_dec25.md)
  **3ba214df5fb8784b392252b6ff4ea6bbcd7d7dc8**.
* [Averages (1)–(2)](overlap_breaking_multiple_averages_dec28.md)
  **36f952f57394c70196c4a27ee3ffef969b4c123a**.
* [Products §5](overlap_breaking_multiple_products_dec28.md)
  **e601c272cdd860351a63a6103559cb2939bde2b9**.
* [Triple (2)–(5)](overlap_ward_contact_triple_dec28.md)
  **dda31d028e02d17063eff537620e3fdbbe68ce2a**.

## 1. The full measured coefficient

Use Transported §1, with the same physical list $U$ on separated
supports, the sixteen local columns with their actual rank choices,
the transported elementary rows at the prescribed widths and scalar
budgets, the observations $(W,A)$ and the complete exterior output.
Keep the actual $Ca^2$ path envelope before the half powers, the
common lift, all shared births and the combined correction on the
equation source. In particular the fine sites of the local and
transported rows are unrestricted. Use spacing $a=a_N$, ratio
$M=a_0/a$, parameter $y=x_N$, bare inverse coupling $\beta_N$,
observing level $t$ and fixed selected period $d$.

Take $Y$ of Transported, with no incidence multiplier. Take the
two numerical polynomials $P,B$ and the passive substitution
$\mathcal C$ in Inverse, using only **local** elementary labels.
Write $T$ also for the exterior polynomial of the numerical
triples of Equation §1. Its coefficient on a physical source
and three local equations in that order is the exact signed
vacuum number there, with each set of three counted once.

On each extraction use the measured comparison $\mathfrak m_N$
of Contacts (1) on the **transported** list and all gauge
observations. Thus keep the original scalar connectors, births,
common fundamental Haar law with $W$ and individual actual
smaller gauge means. Use $\nu(U)$ for the physical marginal with
the original output and history. Write their product with the
permutation from the grouped to the requested order. By convention
this product has no local labels. For any fixed extraction $I$,
$$
 \boxed{\displaystyle
 \left\|\left[e^{-P-B-T}\mathcal C Y
           -\operatorname{sgn}\,\mathfrak m_N\otimes\nu(U)
        \right]_I\right\|_{\rm TV}
 \le C\left(e^{-c y^{1/40}}+\beta_N^{-1/2}\right).}                \tag{1}
$$

There is a stronger statement on coefficients containing local
labels. Write $i$ for the number of local equations, $j$ for the
number of local ordinary labels, $k$ for the number of transported
equations and $r$ for the number of physical occurrences admitting
a cubic. If $i+j>0$, then for every $\epsilon>0$
$$
 \boxed{\displaystyle
 \big\|[e^{-P-B-T}\mathcal C Y]_I\big\|_{\rm TV}
 \le C_\epsilon M^{-2/15+\epsilon}
       + C\,{\bf1}_{\{j=0,\;2i\le k,\;i\le r\}}\,
                                   \beta_N^{-i/2}.}               \tag{2}
$$
In the second term **each** local equation must have two
transported equation partners on a distinct cubic. This
restriction is before the bound on its magnitude.

Restoring $B$ and $T$ gives, on the same list,
$$
 \boxed{\displaystyle
 \left\|\left[e^{-P}\mathcal C Y
     - e^B\big(\operatorname{sgn}\,\mathfrak m_N\otimes\nu(U)\big)
            \right]_I\right\|_{\rm TV}\le C y^{-1/30}.}           \tag{3}
$$
Multiplication by a numerical word uses the complementary sublist
of every factor. With the joint $G_{ij}$ of Table in place of the
actual local pair means in $B$ the error in (3) is at most
$C y^{-1/60}$. The operations are on the coefficient family.
No nonzero entry is divided out in any substitution.

## 2. Exact removal of all numerical triples

For one physical occurrence and three local equations, $T$ already
sums the choices inside the cubic with the direct sign of
Equation §2. Every such monomial has even degree four and is
independent of the observations. In $e^T$ any fixed disjoint set
of $l$ triples occurs $l!$ times before the divisor. Terms with
a repeated label vanish. In $\mathcal R$ of Transported §1 the
remaining assignments are independent of the choice of triple
on the deleted positions, down to their full root sums. Therefore
$e^{-T}\mathcal R$ is **exactly** the part of $\mathcal R$ with
no numerical triples. For any nonempty set the sum over its
splits is $(1-1)^l$. No other direct hit, including a mixed
triple, has been subtracted.

For clarity, each coefficient of $T$ is at most $C y^{-1/30}$.
Use Triple (3) for the actual summed offset bound, with
$a^4\beta_N^{-1/2}$ per root before the local values. For the
three local slots use Local triples (2) and Hölder in the
unmarked vacuum as in Local cubic §4. With $h_{i,v}$ the
local column at site $v$,
$$
 \beta_N^{-1/2}\mathbb E_0
          |h_{i_1,v_1}h_{i_2,v_2}h_{i_3,v_3}|
 \le
 \prod_{\substack{1\le l\le3\\\mathrm{hit\ slots}}}
    \left(\beta_N^{-1/2}\mathbb E_0 |h_{i_l,v_l}|^3\right)^{1/3}
 \le C y^{-1/30}.
$$
Use the Euclidean norms in the product. The estimate holds also
at equal sites. The full root count cancels $a^4$ up to the
fixed volume. The exponential of either sign thus has bounded
coefficients. Transported (1) gives
$$
 \big\|[e^{-P-B-T}\mathcal C Y-e^{-T}\mathcal R]_I\big\|_{\rm TV}
                 \le C_\epsilon M^{-2/15+\epsilon}.              \tag{4}
$$

## 3. Which assignments can still carry a local label

For $i+j>0$ first fix a labeled pairing and a complete assignment
of direct slots in the remaining part of §2. Retain all its
position sums. The estimates here need the proof of Local cubic
§§2–4 **on this assignment**. A bound on the variation of an
aggregate would not by itself allow taking a subsum.

Every scalar pair has a path. A local label in a scalar pair
therefore has a transported partner. Every local label outside
the scalar list is on a double or triple with a path. No
unassigned path, isolated hit, all-local direct group, or
local-local scalar pair is left. In particular there is no
selection by the values of the gauge data or the position of an
untouched physical root. The signs on each fixed record are
exactly those of Local cubic.

The following terms cost at most $C a^{1/5}$ on the whole
residual coefficient.

* The ordinary fine half form or an ordinary hit on a double
  or triple has an extra $a$. Apply Transported (4) with
  fraction one after taking out this power, using (2) there
  with the appropriate hit factors removed. The other fixed
  widths and scalar choices have at most polynomial cost in
  $1+y$ at this step.
* For a scalar pair with one local label use the rotation
  before absolute bounds as in Local cubic §3.
  At a grid root use the exposed rotation. For a surviving
  exposed end the exceptional terminal fraction is at most
  $C(1+y)^C a^{15/4}$, counting the actual fixed ends and
  turns in the other walks. The ray alternative has fraction
  at most $C(1+y)^C a^{9/4}$ by Rays §3, with the other walk
  positions fixed. The scalar site has the two $a^2$ factors.
  Use Transported (4) on the exceptions, and the free stretch
  on the remaining long paths. This works also without any
  direct group. There is no mixed birth.
* For a single path at a multiple root use the exclusion
  and rotation of Local cubic §3. With the other positions
  fixed the fraction lost is at most $C(1+y)^C M^{-1/3}$
  by Projection (1). For zero length the local factors and
  the residual letter, if present, transform at the path
  endpoint. A root free to rotate gives zero. If its frame
  is fixed, the path must cross the annulus at radii
  $M^{2/3},2M^{2/3}$ around the hit. One stretch has at least
  $cM^{2/3}a^{1/4}/(1+y)^C$ bonds. The kernel and the local
  windows are inside the annulus's inner ball. The single
  adjoint Haar mean is zero, with the arbitrary-power error
  of Projection §2. Use (4) of Transported for the lost
  fraction.

Here polynomial factors and the arbitrarily small losses on
the finite list fit in the stated spacing power. These
projections use all summands of the grouped derivative kernel
and the original spins. Selecting the labeled pattern does
not restrict any of the displaced slot or width calculations.

The only remaining way a local label can enter is therefore
one equation at a triple with **two transported equations**.
The local label is unique on that occurrence. This requires
$j=0$, $k\ge2i$ and $r\ge i$. If any condition fails, (4)
and these power estimates already prove (2).

## 4. The allowed assignments

Use Projection §§3–6 on the scalar pairs and on each actual
list of two or three paths at the multiple roots. Apply its
exclusions also at the intermediate ternary subcells, with
the small windows fixed. All lost fractions fit the preceding
power error by Transported (4). Local stencils lie inside
the kernel neighborhood. The two-use invariant tensor is
the product of the adjoint metrics divided by three. At
three uses take the two oriented volume tensors divided by
six. The single fundamental Haar law of the exterior paths
includes the original joint test of $W$.

The estimates on the remaining local singlets use the following
order.

1. On longer chains or intermediate tree tails use Passage
   (1), (4), (7) with the full translated lists of Orbit.
   The choice of labels leaves all translates in the prescribed
   position calculation, with the original support tests,
   weights and exclusions. At a mixed triple hold the local
   stencil in the hit window and include it in the excluded
   derivative ball as in Local cubic §4. The cost in this
   error is polynomial in $1+y$. A double still has one
   centered coordinate, a triple none. The result after the
   root sums is at most $C e^{-c y^{1/20}}$.
2. On the short part hold each local choice stencil in the
   actual first-step density with overlapping link arguments
   read once, as in Local cubic §4. This leaves the short
   cover and the subsequent weights of Short unchanged.
   For $p\ge1$ doubles, after the root prices, Short (1) gives
   $C_\epsilon M^{3p/2-7p/4+\epsilon}$. For $p=0$ its error
   in using the product of unmarked means is at most
   $C_\epsilon M^{-3/2+\epsilon}$ including the polynomial
   stencil costs. These errors allow arbitrary fixed powers
   of $1+y$.
3. For the **leading means** keep the actual offsets.
   With the grouped majorants removed all transports have
   norm at most one. Each triple contains at most one local
   column. Its first absolute moment is bounded by its
   second moment to power $1/2$ by Table §4, uniformly at
   its actual site. Restore the exclusions of the smaller
   gauge averages on this numerical expression as in Short
   §5. Apply Averages (2) to these sums before taking
   variation of the remaining physical marginal. Products
   §5 bounds that marginal for every remaining sublist.
   The scalar budgets at the prescribed widths are bounded
   on the leading term. Hence for $l$ triples their price is
$$
        C\left((d/a)^4 a^4\beta_N^{-1/2}\right)^l
                          \le C_d\beta_N^{-i/2},\qquad l\ge i .   \tag{5}
$$

All steps keep the actual order of sites in an assignment and
sum over the physical roots of the unhit rows. In particular
no small power in $M$ is inferred from the logarithmic factor
in (5). The stretched exponential here is absorbed by
$\beta_N^{-i/2}$ at fixed $i$, since $\beta_N$ lies between
fixed positive multiples of $y$ by Local triples §1. This proves
(2).

## 5. Restoring the measured pair means

If there are no local labels, (1) is exactly Contacts (1).
If there is a local label the comparison on that coefficient
is zero and (2) proves (1). When no transported labels are
present one can use the power error of (4) directly with the
unhit physical rows and the original observations in place
of the independent gauge comparison.

By Table §4 every entry of $B$ is bounded, including the
deterministic profile sums and spin transitions. Thus so is
$e^B$. In $e^{B+T}$ any term involving $T$ costs at most
$C y^{-1/30}$. The comparison on every complementary sublist
is bounded by Averages and Products with the fixed scalar
budgets. Multiplying (1) by $e^{B+T}$ therefore gives (3).
The last replacement follows by telescoping the bounded
factors using Table §4 and Moments (2) on the original
discrete sums. All these estimates also admit the smooth
diagonal choices of $P$ in Inverse.

The exact inverse of the operation in (1) first restores
the numerical exponential $e^{P+B+T}$ and then uses the
positive matching operation of Inverse §1 on the extended
family. It requires the coefficients with all prescribed
passive insertions. In particular $P$ can grow by powers
of $M$ and a mass response need not vanish. Equations
(1)–(3) give neither convergence of those bare entries
nor the calibration of a renormalized physical Ward identity.
They use no concentrated moving counting balls, no interchange
of limits and no grade change.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
