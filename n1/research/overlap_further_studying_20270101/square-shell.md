# The chiral difference at one resolution with only low insertions

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. Assume the A hypotheses of
[the calibrated cubic](square-source.md) and
[Low words](low-words.md). Use the reflected convention of that
calculation throughout or take its mirror throughout. All quantities
in the fit below are **physical A measurements**, with the cutoff
removed at fixed period before taking the period limit. The test of
the result on the auxiliary periodic torus is separate.

## 1. A constrained subtraction in A

Keep $P_l$ of the cubic calculation. For the angular average
one can take finite quadrature on the local coefficient through
dimension six, since its spin representations are finite. All
the estimates in that calculation are unchanged. To justify
projection when a coefficient is only determined within an
error, rotate its entire expansion using covariance, average
the rotated coefficient and bound the errors on the finite
list. Use $q$ and the scalar projection as there, projecting
onto opposite spin zero and weight zero. The group for this
projection preserves the line of $q$. Put
\[
         P^0_l=M^{-6}P_l,\qquad
         H_{l,j}=M^{-1/2}\mathcal J_\mu(\partial_\mu F_{l,z})
                                  X_{l,j}(z) .                      \tag{1}
\]
The odd words are those for $w=11/2$ in Low words with the shell
on a fixed scaled annulus. The center $z$ is implicit for $P_l$.
The inputs in each term of (1) have dimension at most $9/2$ and
there are at most **four** separated fields counting the current.
Centering singleton fields always uses A.

Use a fixed family of low exterior rows separating $U_6$ with
row map $B$, and write $c_A$ for their integrated connected
readings, as in (1) of Low words. Solve just the bounded least
squares problem
\[
 t_l\in\underset{\|t\|\le M^{1/10}}{\arg\min}
          \left\|c_A(P^0_l)-\sum_j t_j c_A(H_{l,j})\right\| .        \tag{2}
\]
Complex coefficients are allowed. Choose the least norm minimizer
if necessary. The data in (2) do not require a precomputed
scalar square. For example one may take each exterior centered.
Then, with $\mathcal W_l=M^6(P^0_l-\sum_j t_{l,j}H_{l,j})$,
\[
   \omega_A(\mathcal W_l)=\xi,\qquad
   \|c_A(\mathcal W_l)\|\le C M^{-0.89}.                              \tag{3}
\]
The first identity uses the unit integrals, constancy and the
vanishing of the vacuum flux on each odd word. The second
holds also on **any fixed** further separated exterior with
error $O_W(M^{-0.87})$.

Here is the bound that makes (2) possible at one scale. Write
$x_l^{\rm phys}$ as in (5) of the cubic calculation and take
$D_l=M^{-4}I_l A_l$ for the odd words through $11/2$.
By (2),(4),(5) of that calculation,
\[
 \begin{split}
   |b_l| &\le C M^{2+4\epsilon},\qquad
   |\tau_l|^{-1}\le C M^{4\epsilon},\qquad\epsilon=1/100,\\
   \|I_l^{-1}x_l^{\rm phys}\|&\le C M^{3/2+8\epsilon}.
 \end{split}
\]
Take the same nested complements for the two uses of $I_l$.
There is a trial vector
\[
     t_* = M^{-3/2} A_l^{\rm right} I_l^{-1}x_l^{\rm phys},
        \qquad \|t_*\|\le C M^{0.08},
        \qquad M^{-1/2}D_l t_*=M^{-6} x_l^{\rm phys}.
\]
It is feasible eventually. The shell error on this trial from
Low words is $O(M^{-6-0.97+0.08})=O(M^{-6-0.89})$.
The product error on the same trial is $O(M^{-6-0.93})$ by
(6) of the cubic calculation. This proves (3) by minimality.
The fit need only be within $O(M^{-6-0.89})$ of optimal.
For the extension to other rows, both the product and the fitted
shell have common centered outputs through six, the latter
$M^{-1/2}q D_l t_l$, with error $O(M^{-6-0.87})$ using the
larger allowed norm in (2). Their difference is bounded in
fixed physical coordinates by inverting the fixed minor $B$
in (3). Test that difference on the desired exterior. This
also controls the error for all minimizers.

The factor $M^{-3/2}$ in the trial is essential. Applying just
the generic bound on $D_l^{\rm right}$ to a norm of the primitive
in physical coordinates could lose powers on its low components.
The proof uses the actual current column $\tau_l$ on the supplied
cubic, including the canceled pairs of the physical representative.
The fit determines the variation, and need not select the same
primitive modulo closed fields.

## 2. A one-row test on the periodic geometry

Use either auxiliary geometry of [Undivided pair](undivided-pair.md)
with its notation $p,b,s$. This includes the magnetic option with
the corresponding common local chart. Use $p$ unnormalized with
the same scalar compensation for all words. Use the same A
representatives as above and a fixed center in the chart. At a
fixed $M$ define a row on the columns $Z=(P^0_l,H_{l,1},\ldots)$ by
\[
       d(Z)=p(Z)-b\,\omega_A(Z).
\]
Let $R$ be any row of coefficients on the finite tests of $c_A$,
and set
\[
 \delta_l=\|d-R c_A\|,\qquad
 E_m=|s-p(P_l)|,\qquad
 E_h=M^6\left|\sum_j t_{l,j} p(H_{l,j})\right| .
\]
The norm in $\delta_l$ is on the finite columns, before multiplying
by $M^6$. It suffices to know **row space membership to a given
accuracy**, with a bound on the size of the row. In particular
there is the inequality
\[
 |s-b\xi|
 \le E_m+E_h+M^6(1+M^{1/10})\delta_l
                         +\|R\|\ \|c_A(\mathcal W_l)\| .             \tag{4}
\]
This is a finite linear comparison once the A limiting data are
specified. It follows by applying the row error to the coefficient
vector $(1,-t_l)$ and using (3). At an approximate A reading add
its actual errors before multiplication by those same coefficients.
The unknown scalar occurs in $d(P_l^0)$. A useful **proof** of
the row estimate must control the common local subtraction
independently, not fit an unbounded row to that unknown number.

For instance, suppose the compensated periodic signal has
$s\ge s_*>0$ and $0\le b\le B_*<\infty$ with $B_*>0$.
If the two movement and shell errors have zero ordered upper
limits at each fixed $l$, $\delta_l=O(M^{-6-0.9})$ and
$\|R\|=O(M^{1/2})$ in those upper limits, (4) implies
$\xi\ge s_*/B_*$ in the real pure orientation. The movement
uses only three changes of profiles for each quadrature term
as in [Magnetic comparison (1)](magnetic-comparison.md), also
for signed unit tests. The shell error uses only empty-region
current conservation on the periodic complement beside products
of the low fields. It requires no variation of a periodic high
field. All movements and shell estimates are on ordinary
separated words at each fixed resolution.

## 3. Which part of a common comparison suffices

Here is an explicit sufficient hypothesis for the row estimate.
For **just** the indicated columns require local coefficients
$L_Z\in U_6$ with
\[
 \|c_A(Z)-B L_Z\|\le C M^{-6-0.9},\qquad
 |p(Z)-b\,\omega_A(Z)-m(L_Z)|\le C M^{-6-0.9}                       \tag{5}
\]
for a common bounded linear form $m$ on $U_6$. Then take $R=m B^\dagger$.
No periodic spectators are needed in (5). One may use a radial
output profile with arbitrarily many vanishing moments as in Low
words, since a translation-invariant one-point functional
reads only its integral.

For clarity, (5) follows by the following restriction of the
argument of [Functional §5](../mass_gap_20261227/gap_periodic_functional_dec27.md)
under its prepared-array bounds, the corresponding undivided
terminal upper bound, the same common A and auxiliary field
comparison on the chosen cover, and transfer of A nulls **in the
one-point row through six**. The cited display (9) is stated for
pairs. To use it for up to four labels the extra steps are as
follows.

* In thin units the current in $H_{l,j}$ has bounded coordinates
  by Symmetry §8, since the shell derivative contributes $M$.
  The other factors of $H_{l,j}$ are bounded by definition.
  Each $M^{-3}$-scaled mass field in $P_l^0$ on its unit
  profile costs at most $C M^{0.02}$ in thin units by Ring (5).
  Thus the total conversion costs at most $C M^{0.04}$.
* Above the merging level apply the difference recurrence of
  Functional (3)–(5) to nonempty subsets in increasing order
  of cardinality. In the forcing term every partition into
  at least two pieces has only proper subsets. Telescope the
  product, changing one of their entries or one unmarked hit,
  and pay the finite multiplicity with the fixed degree constant.
  The absolute input bounds of Expansion Lemma 1 grow only as
  fixed powers of $M_{l,s}$ and $\Xi_l$. Hence each forcing
  difference has the same additional $e^{-c u_s}$ as for two
  labels after reducing $c$ a fixed number of times. Propagating
  the linear same-subset difference uses (4) there. The emitted
  scalar differences obey the same summable estimate before
  summing over the higher levels.
* At the merge use all partitions of each subset in Expansion
  (9)–(12). For the exceptional disjoint supports use the full
  core in Functional §5, whose covering number pays for the
  sum over all its sites regardless of the partition. One
  distinguished changed hit in the exponential packing costs
  the same spare cover as for the pair. No spectator term
  occurs. Below the merge there is just the one tuned variable
  with the bound in Functional (10). Its full comparison uses
  (11) there, preserving the scalar compensator. One must
  retain the cancellation before estimating this variable.
* Center at A and take $w=6$, $\epsilon=1/100$ in the final
  bound of Functional §5. The cost in thin units is
  $C\Xi_l^C M^{-7+3\epsilon/2}$. Even after the $M^{0.04}$
  conversion above and $M^{0.01}$ for $\Xi_l^C$ this is
  $O(M^{-6-0.9})$. Use (5) with the resulting A output, passing
  to the quotient by the assumed one-point null transfer.
  The A numbers in both comparisons must agree to this accuracy.

This identifies where the common high-output estimates are still
needed in such a proof. The insertions of the test (4) themselves
use no high fields, no separate scale for a primitive and no
division by a periodic partition function. We have not proved
the needed physical comparison or a joint positive lower estimate
on the selected trajectory here.
