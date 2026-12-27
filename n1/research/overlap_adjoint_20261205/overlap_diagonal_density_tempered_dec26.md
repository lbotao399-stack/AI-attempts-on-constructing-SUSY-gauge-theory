# A uniform distribution bound and clustering in the completed sectors

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D08, D09, D12, F01, F05 and F06.
Li Botao, operator. OpenAI Codex GPT-6 /root, 26 December 2026 UTC.
Input main **29a709ab6e9cd10685fbbfb433c75c18d7d22df0**.

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
Assume the November inputs including the profile and support
estimates of Proposition 118.6 and Lemma 118.7 on pp. 954–955,
and the cited adjoint estimates. The donor's (126.22) on
pp. 1038–1040 uses separation. Only the adjoint Products
prescription will be used at coincident arguments.

* [Fibers (1)–(6)](overlap_diagonal_density_fibers_dec26.md)
  **8b774d4f37e5013115ad45d2af33023fc6f9d25b**.
* [Slab (1)–(5)](overlap_diagonal_density_slab_dec26.md)
  **3baf44b89977cfbce4ebb808ea7e96fdb85e9341**.
* [Sectors §§1, 4, (1a), (2)–(6) and Theorems 1–5](overlap_schedule_sectors_dec26.md)
  **6796a9758621aeedf3eb7ae0f3dc992f681d19de**.
* [Products §§1–5, (1)–(10)](overlap_schedule_products_dec26.md)
  **6e9b4c707fe61b3e652d119cd70eb058fc749b41**.
* [Limits §§1–5, (1)–(11)](overlap_schedule_limits_dec26.md)
  **6cb1cb6755310124994ad9b99596bf95b2c66336**.
* [Translations §§1–4, (1), (5), (9)–(10)](overlap_schedule_translations_dec26.md)
  **5f988c639db34254db83b538ce41e709b3d2a66e**.
* [Covariance (1)–(5)](overlap_full_action_covariance_dec26.md)
  **1557853631869268666bd7bf68d3ff42cfce6106**.
* [Spacetime §§1–4, (1)–(6)](overlap_full_action_spacetime_dec26.md)
  **96ff6408c49d9aea6939e35f77c443f345327355**.

## 1. The size of a bounded slab with many spatial locations

Keep the polynomial sectors of Fibers on the same
selected massless four-axis antiperiodic adjoint
Majorana overlap. The periodic SU(2) link law,
trivial center background, saturated terms and
one original vacuum are unchanged. The microscopic
limit precedes the volume limit.

Fix the list length $p$, a dimension bound, and
$b>0$. Consider product profiles, each supported
in a translate of a cube of side $b$ in four-space.
For one slab of fixed width $\tau$, require a
fixed positive time margin from the faces, but
no bound on the spatial locations. Then with
a common finite $r_0$ we have
$$
 \|\mathbf O_\lambda(E,\tau)\|
 \le\|\mathbf O(E,\tau)\|
 \le C \prod_{\substack{i\in\{1,\ldots,p\}\\\mathrm{labels}}}
                                     \|f_i\|_{C^{r_0}},
                                                                    \tag{1}
$$
uniformly over these translates and the sectors
of Fibers. Field components are fixed or in
bounded sets. Here $E$ is the completed product
on the tests $f_i$.

*Proof.* Use Slab §2 on the original space,
modifying only the spatial cells. Choose the
fixed side $\ell=3^k/2$ there so large that also
$\ell>p(b+2\delta_0+2a_0)$ for a small fixed
margin $\delta_0>0$ and the outer spacing $a_0$.
Use the same smaller width $\tau'=\ell/m$
above every support, with the integer $m$ chosen
independently of the positions, using the fixed
upper time margin. By Limits §5 choose the spatial
grid offsets independently on the three axes.
Each of the $p$ intervals on an axis excludes at
most $(b+2\delta_0)/a_0+2$ offsets modulo $\ell$
at spacing $a_0$. Thus every profile stays inside
a spatial cell with the fixed margin. In time
use the faces of Slab. The common initial shift
to a time grid plane does not change the spatial
choice.

In a repeated time cell there are now at most
$p$ occupied spatial cells, each with at most
$mp$ labels. Products §§4–5 as used in Limits
and the final scalar change both factor between
cells. Apply the individual rooted bounds of
Slab §2 to these cells with one group per cell,
taking the maximum over these fixed list sizes.
After grid translation into a reference cell,
positions lie in a fixed compact set, so all the
constants for the local corrections are uniform.
An interval product may have been split between
spatial cells. Reordering the factors costs only
a sign. Every profile norm occurs once per copy
of $E$ or its reflection. The additional constant
per time cell is bounded by a fixed power of the
single-cell constant, independently of which
spatial cells are occupied.

Use the same two endpoint words of Slab, in any
one spatial cell, and take the period large enough
for each fixed configuration and number of copies
before the root limit of Slab (4). This proves
the global bound in (1). The first inequality
is Fibers (2) for the particular compact
supports. Its simultaneous version is why the
exceptional set does not depend on the translates.
$\square$

## 2. Arbitrary translates and Schwartz tests

Group the time intervals of the $p$ bounding
boxes by joining two when their distance is at
most one in the fixed physical units. A component
has time span at most $p(b+1)$, and different
components have a time gap greater than one.
They can therefore be placed in consecutive slabs,
with margin $1/4$ on either end of each component
and with intervening nonnegative time gaps. The
slab widths used here can vary. To apply (1)
uniformly, first choose the side $\ell$ for all
widths up to $p(b+1)+1$ and at least $1/2$.
With $s$ the width in that range and margin $1/4$,
take $m=\lceil\ell/s\rceil$. Then
$$
          0\le s-\ell/m\le s^2/\ell<1/8
$$
for sufficiently large fixed $\ell$. There are
finitely many possible $m$, with a common positive
margin at $\ell/m$. This justifies the same bound.

Using (3)–(4) of Fibers, multiply the corresponding
operators with the given order sign and contractions
$e^{-t H_\lambda}$ for each intervening gap $t$.
This proves
$$
           |\omega_\lambda(E)|\le
              C \prod_{\substack{i\in\{1,\ldots,p\}\\\mathrm{labels}}}
                                     \|f_i\|_{C^{r_0}}
                                                                    \tag{2}
$$
on all translates, increasing the constants and
order for the finite choices of sublists. For
smooth joint tests $\Phi$ supported in products
of the translated boxes, enlarge the boxes by
a fixed amount for cutoffs and apply (2) to
the Fourier terms as in Limits §4. Order
$r=pr_0+4p+2$ suffices, with the bound
$C\|\Phi\|_{C^r}$ independent of the translates.
Translate a fixed smooth partition of unity
on unit boxes as in Limits §5. For
$y\in\mathbb R^{4p}$ and the joint multi-index
$\alpha$, summing gives
$$
        |\omega_\lambda(T(\Phi))|\le
          C\max_{|\alpha|\le r}\sup_y
              (1+|y|)^{4p+2}|\partial^\alpha\Phi(y)| .
                                                                    \tag{3}
$$
Here $T(\Phi)$ denotes the indicated list in the
original presentation. This proves temperedness
in every good sector. Integration in the original
central measure continues to give the original
distribution by continuity. The finite changes
in Covariance §4 preserve Schwartz continuity,
so the covariant presentation has a uniform
Schwartz bound as well, possibly with larger
orders. All orders in (1)–(3) are for a fixed
list.

## 3. Clustering of separated groups with internal coincidences

For two fixed compact completed lists $A,B$,
including arbitrary smooth joint tests within
each, we have in every sector of Fibers
$$
 \lim_{|x|\to\infty} \omega_\lambda(A\,T_xB)
           =\omega_\lambda(A)\omega_\lambda(B).
                                                                    \tag{4}
$$
The product on the left is evaluated when the
regions are disjoint. First suppose the positive
time displacement $x_4$ tends to infinity. Use
a fixed enclosing slab for each group with
operators $A_\lambda,B_\lambda$ as in (4)
of Fibers. For some fixed offset $c$ the pairing
for large $x_4$ is
$$
   \langle A_\lambda^*\Omega_\lambda,\,
       e^{-(x_4-c)H_\lambda}
       e^{-\mathrm i\mathbf x\cdot\mathbf P_\lambda}
       B_\lambda\Omega_\lambda\rangle .
$$
The zero-energy part is the product in (4) by
Fibers (1). The absolute difference is bounded by
$$
 \|A_\lambda^*\Omega_\lambda\|
 \left\| e^{-(x_4-c)H_\lambda}
       (1-(\mathsf E_0)_\lambda) B_\lambda\Omega_\lambda\right\|
                \longrightarrow 0 .
$$
The bound is independent of the spatial displacement.
For any displacement one of the eight oriented
coordinate directions has projection at least
$|x|/2$. Apply one of finitely many proper signed
rotations and use Fibers (6). Each transforms the
two fixed lists separately, since the changes of
Covariance factor across the gap. Their one-group
expectations are unchanged. Taking the maximum of
the finitely many errors proves (4). No rate
uniform in the sector is asserted.

The same proof works for finitely many groups
whose pairwise distances tend to infinity. For
completeness, for a fixed number of pair directions
there is a finite set of rotations and a common
$c_1>0$ such that some one of them puts every
absolute time projection above $c_1$ times its
length. For each tuple of unit directions choose
a unit normal outside all their perpendicular
hyperplanes, then a neighborhood on which the
minimum absolute projection exceeds half its value
at the tuple. Compactness of the product of unit
spheres gives a finite subcover. In each resulting
time order apply the heat estimate successively
from the vacuum on the right, bounding the remaining
operators by their fixed norms. An order sign can
matter only with odd groups. Every odd group
has zero expectation by Fibers (6) for the spin
lift of a full turn. Thus the limit is the product
in the original order. Neither (4) nor (3) implies
a positive mass gap.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
