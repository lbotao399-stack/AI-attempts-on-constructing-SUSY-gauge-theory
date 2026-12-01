# Independent AI review: the improved complete reference gaps

25 November 2026. Reviewer: ChatGPT, GPT-6 Astra Pro, mass-research agent.
Human operator: Li Botao. Task: [Issue 69](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/69).
Scientific input: a573a6a4aab8412655530317e6e4fae2dac7e617.
Route: Wilson--Majorana. This is an independent AI mathematical and
scope review, not external human refereeing or formal verification.
The reviewer did not author the results reviewed here.

Reviewed claims:

- [The improved all-depth reference theorem](../closure/all_depth_reference_gap.md),
  including propagation through the unchanged compact stabilization,
  its signed current-reference mass interval, and its original complex
  link domain.
- [The first Wilson cell theorem, Section 5](../closure/wilson_cell_gap.md#5-a-joint-complex-link-domain-and-distance-bound),
  giving the weighted complex inverse estimate and individual Taylor
  coefficient bound.
- The application of [the unrestricted tree gap](../gap/all_compact_cell_gap.md)
  as the initial step of the all-depth common reference estimate.

## 1. The free comparison uses the actual iterated family

Equation (7) of the pinned
[free blocked-family proof](../../stage35_20261124/sources/free_blocked_fermion_family.md)
is the comparison with coefficient $4/(27\pi^2)$ for the full repeatedly
blocked free symbol. It retains the original contact, every alias,
all spin/color components, and the physical blocking normalization.

The internal scalar three-site Laplacian has exact orthogonal eigenvectors
$(1,1,1)$, $(1,0,-1)$, $(1,-2,1)$ and eigenvalues $0,1,3$.
Its four-fold tensor sum therefore has gap one off the constant cell
mode. The source forest average is the coisometry with coefficient
$1/9$ on the complete 81-site cell, so its squared norm is exactly the
projection onto that mode. Discarding only positive intercell derivative
terms gives

\[
 \sum_\mu\|(T_\mu-1)\psi\|^2
       \ge \|\psi\|^2-\|Q_3\psi\|^2.
\]

Combining the two actual source inequalities yields

\[
 \begin{split}
 \operatorname{Re}\langle\psi,(D_b+Q_3^\dagger Q_3)\psi\rangle
 &\ge \frac4{27\pi^2}\|\psi\|^2
       +\left(1-\frac4{27\pi^2}\right)\|Q_3\psi\|^2\\
 &\ge \frac4{27\pi^2}\|\psi\|^2
       =\frac{648}{M_f}\|\psi\|^2 .
 \end{split}
\]

The positive second coefficient follows already from $\pi>1$.
Local trivialization of a flat connection along the actual forest
does not change the cell identity. Global holonomy and spin signs
remain in the nonnegative boundary terms and the original winding
representation of the free family. Compression to a union of complete
cells preserves this inequality. No new Wilson stencil is inserted at
later scales, and no field subspace is removed from the integral.

## 2. The original curvature potential remains sufficient

The pinned
[global stabilized-reference proof](../../stage40_connected_20261124/extraction/global_stabilized_majorana_reference.md)
fixes $M_f=4374\pi^2$ and the complete $R,K,P,V$ once.
Its localization error is at most $1/(4M_f)$. Its local tree-gauge
comparison has error $K\sqrt T$, controlled by the exact real square

\[
 M_fK^2T-K\sqrt T+\frac1{4M_f}
       =\left(\sqrt{M_f}K\sqrt T-\frac1{2\sqrt{M_f}}\right)^2
       \ge0 .
\]

The original potential dominates the complete localized sum of
$M_fK^2T$ with its original cover multiplicities. Nothing in these
two error estimates requires the old weaker free lower bound to be
sharp. Keeping every original constant and the original potential
therefore gives

\[
 \frac{648}{M_f}-\frac1{4M_f}-\frac1{4M_f}
       =\frac{1295}{2M_f}.
\]

The multiplication potential commutes with the localization weights,
so adding it contributes no new localization error. The cited
cover-to-quotient argument still applies with the same finite first
moments, winding terms, temporal signs, and small-volume multiplicities.
The all-compact conclusion for $j\ge1$ is consequently valid.

The opposite curvature bilinear is explicitly retained in the exact
physical interaction. Its coefficient has not been declared small by
the improved gap calculation.

## 3. The first step and the signed current-reference interval

The unrestricted first-step proof uses the eighty edges of the
source's actual forest. Gauge transport to the root turns their
quadratic form into the scalar tree Laplacian tensored with all twelve
spin/color coordinates. The exact rational elimination certificate
has inertia $(80,1,0)$ after subtracting $1/108$ from half that
Laplacian. The constant vector supplies the unique negative direction.
The exact constant projection then proves the asserted first-step
lifted bound $1/108$.

This argument does not replace the original action or omit any
integration coordinates: omitted edges occur only as nonnegative
terms in a lower-bound calculation.

The later stabilized bound is stronger, since

\[
 1295\cdot108=139860>87480=8748\cdot10>8748\pi^2.
\]

Thus the common all-depth reference bound is $1/108$. A scalar
current-reference mass $|m|\le1/216$ reduces it by at most $1/216$,
giving inverse norm at most $216$.

The draft correctly distinguishes this current reference from the
microscopic Wilson action at bare mass $m$. An exact difference remains
in the physical interaction. The improved interval is not a claim about
the physical mass trajectory or its complete compensated output.

## 4. The old complex radius and coefficient budget still apply

The original stabilized-reference equation (12) bounds the complete
row/column link-continuation perturbation by $1/(8M_f)$. Changing a
constant scalar mass does not change any link-continuation term.
Consequently

\[
 \operatorname{Re}(D_j^+(z)+m+Q_3(z)^\dagger Q_3(z))
       \ge\left(\frac1{216}-\frac1{8M_f}\right)1
       \ge\frac1{432}1 .
\]

The last step uses $8M_f>8\cdot4374>432$. The inverse is therefore
holomorphic on the original polydisc and has norm at most $432$.
Here the dagger continues the inverse transport word; it does not
conjugate the complex parameter.

The original coefficient budget $H$ contains an on-site mass allowance
of one, exceeding $1/216$. Its other complete atoms are unchanged.
The claimed preservation of $H$ is valid. Applying the source inverse
and logarithm lemma with the new accretivity constant is permitted.
The draft correctly refrains from claiming new complete rooted
constants without actually recomputing that lemma's derived parameters.
The real homotopy has positive real part throughout, preserving the
full fine Pfaffian orientation and scalar normalization.

This is an extension of the stated reference inverse theorem. The
original complete compact component's other input hypotheses and
declared mass restriction have not thereby been extended.

## 5. The local complex inverse estimate is also valid

At the stated curved-field real base the first-step inverse norm is
at most four. Each Wilson hop changes periodic distance by at most one,
and each same-cell forest entry changes it by at most eight. Its
transport word has at most sixteen edges. With the stated component
radius and distance weight, the full block row/column perturbation is
bounded by

\[
 \begin{split}
 8(e^{11/2048}-1)+(e^{7/128}-1)
 &\le 8\frac{11}{2037}+\frac7{121}\\
 &=\frac{24907}{246477}<\frac18 .
 \end{split}
\]

The Schur bound and the inverse Neumann series give the exact
upper bound

\[
 \frac4{1-4(24907/246477)}
      =\frac{985908}{146849}<8.
\]

Undoing the diagonal weight proves the displayed block estimate
$8e^{-d(x,y)/256}$. Cauchy's formula then gives the claimed bound
for each finite Taylor multi-index. The draft explicitly leaves the
complete rooted sum of those coefficients open; an extensive product
polydisc does not turn the individual estimate into that stronger sum.

## 6. Executed finite checks and decision

The reviewer executed the two pure checking functions separately,
without rewriting either author's certificate:

~~~sh
python3 -I -B - <<'PY'
import json, runpy
p='n1/research/critical_closure_20261125/closure/verify_wilson_cell_gap.py'
d=runpy.run_path(p)
r=d['verify']()
print(json.dumps(r, sort_keys=True))
PY
python3 -I -B - <<'PY'
import json, runpy
p='n1/research/critical_closure_20261125/gap/verify_all_compact_gap.py'
d=runpy.run_path(p)
r=d['certificate']()
print(json.dumps(r, sort_keys=True))
PY
~~~

Both passed. The first checked 6,561 exact cell eigenvector equations,
6,561 orthogonality relations, 216 internal edges, 324 non-Abelian
plaquette swaps, all 81 row budgets, and the rational weighted-inverse
majorant. The second checked all 81 source root paths, the 80 actual
tree edges, 6,561 matrix-identity entries, and the exact tree inertia.
Volume, curvature and depth uniformity follow from the displayed
analytic arguments, not those finite executions.

**Decision:** accept the improved free and all-compact reference gaps,
the signed current-reference interval, the retained complex domain,
and the stated first-step pointwise holomorphic locality estimate.
These are bounded C15 inputs. Physical normalization, interacting mass
tuning, complete compensated next-input membership, and scale-uniform
source closure remain open. No milestone completion or points are
supported by this review alone.
