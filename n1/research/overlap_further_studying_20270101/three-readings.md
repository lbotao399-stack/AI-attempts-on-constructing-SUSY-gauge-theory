# One calibrated index response for each of the three lifts

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. Use [the index response](index-response.md),
including its common-schedule assumptions. Add
[Physical §§1–5](../overlap_quantum_supercharge_rigidity_20261229/physical.md),
in particular its finite list ranks. The relevant input about
physical fields is **before** taking the associated graded in
[Incoming (I4)](../overlap_adjoint_20261205/current_rays_20261228/Incoming.md)
(blob c9bd49003f44b843b9ffeb5f79ceac061da54bae). We give a bounded
choice of the full representatives and an observable with an exact
zero alternative. There is no numerical lattice estimate of its sign
in this note.

## 1. Simultaneous choice of representatives

Take the cut through $N=16$. We use the reflected coordinates of
First, $\sigma=-1$ in the index formula. Mirror all the choices for
the other convention. Start after the free cancellation, on the
filtered jet space with the **full** matrix $T_l$. Use
$s_l=-\zeta_l$ and $\alpha_l$ of Physical (a),(b).
Thus $T_l/s_l\to\delta$, $\alpha_l/s_l\to0$, and
$|\alpha_l|\ge c M^{-4\epsilon}$ with $\epsilon=1/100$.
Let $D$ act on $H(\delta)$ by the supplied list action. Choose the
following fixed homogeneous basis in each grade.

* Use $y,\delta y$ for the pairs of $\delta$.
* For the $D$ pairs use $EF,EDF$, with the lists chosen so that
  their classes give bases of the sources modulo the kernel and of
  the image. Here $D$ on a list denotes the supplied list derivation.
* Use $EG$ for representatives of the nine cohomology lines
  $H(D,H(\delta))$. In particular $EDG=\delta z_G$ for some
  homogeneous $z_G$ (possibly zero).

Such choices follow from generation by the lists on this cut and
the well-defined list action. Linear combinations are allowed.
Group the first and second members of all pairs as $Y'$ and $Z'$,
and the nine other vectors as $A'$. Use the same filtration and
weight and charge splittings. The actual columns for these three
groups are as follows:
\[
 \begin{array}{c|c|c}
 Y'_l & Z'_l & A'_l\\ \hline
 y & \delta y & \\
 V_l(F) & EDF &\\
 & & V_l(G)-(\alpha_l/s_l)z_G .
 \end{array}                                                       \tag{1}
\]
Here $V_l$ are the full filtered product lifts of Incoming, with
the finite linear combinations fixed above. In particular all three
groups tend to the fixed basis. Assign to the $Y'$ columns the
diagonal matrix $S_l$ with entries $s_l,\alpha_l$ in the two rows.
In the coordinates (1),
\[
      T_l\iota_{Y'} S_l^{-1}\longrightarrow\iota_{Z'},
      \qquad T_l\iota_{A'}/\alpha_l\longrightarrow0 .                \tag{2}
\]
The latter assertion uses
$T_l V_l(G)/\alpha_l\to EDG=\delta z_G$ **including the lower
coordinates**, hence the correction in (1). No convergence rate
of the product columns themselves relative to $\alpha_l$ is
required. In particular asymptotic diagonal rank information alone
would not justify (2).

Put $C_l=(T_l)_{Z'Y'}$. Then $C_l S_l^{-1}\to1$. The inverse
of $C_l$ can be large. Nevertheless
\[
 \|C_l^{-1}(T_l)_{Z'A'}\|=o(1),\qquad
 \|(T_l)_{A'Y'}C_l^{-1}\|=o(1).                                     \tag{3}
\]
Indeed $C_l^{-1}=S_l^{-1}(C_l S_l^{-1})^{-1}$,
$\|S_l^{-1}\|=O(|\alpha_l|^{-1})$, and the $A'$ part of the
first limit of (2) is zero. Use (5) of
[Axial inversion](axial-inversion.md) with these blocks, and
compose the resulting section with the free section there. Denote
the composite by $e_l$. It is a filtered chain inclusion with a
uniformly bounded filtered chain retraction. The section and
retraction converge to the corresponding inclusions and projections
in the limiting splitting. In particular their associated graded
maps on homology have uniformly bounded inverses on their images.
All matrices for this step use field lifts, the specified generator
scales, pair columns and rows into pair targets. The $A'A'$ matrix
is not needed to construct the section.

By (2)–(3) the final normalized charge is $o(|\alpha_l|)$ in
norm. Its only possible entries are
\[
        e_l u\longmapsto k_l\,e_l w,\qquad
 (u,w)\in\{(Y,X),(U,C_4),(V,Z)\},                                    \tag{4}
\]
where the three $k_l$ need not be equal. Indeed the graded
cohomology support and all drops are as in
[Reduction §3](reduction.md). Here (4) means the equality
$d_l e_l u=k_l e_l w$ in the original physical complex in
normalized coordinates. In particular it includes the possible
$(8,0)$ component of the representative of $Z$. Dropping the
correction to the representatives while dropping the $(8,0)$
equation of the index response would not give (4).

## 2. One scalar numerator

Write $U_l=j e_l u$, $W_l=j e_l w$ for a source and its target,
with the same profile in a ball inside the shell. For each arrow
choose an exterior $O_l$ such that
\[
     \omega_\infty(W_l O_l)\to1,\qquad
     \omega_\infty(\mathcal A W_l O_l)\to r_w .                       \tag{5}
\]
In fact the limiting target of (1) is a nonzero free field with
signed axial charge $r_w$. Choose a single nonzero free pairing
across a plane as in Axial inversion §2 and divide by its value.
The separated limit, (3) and the free Ward identity give (5).
If needed replace the exterior by a finite linear combination of
low words, approximating just the two pairings to $o(1)$ by
Generation as there. No approximation of the varied pairing is
being substituted in the next formula.

Set $r=r_u$ and use the index operator $\mathcal I_a$ of
[Index response (4)](index-response.md). Denote the iterated
lattice limit at fixed $l$ by brackets. Use the actual centered
representatives of each indicated word in those brackets. Form
\[
 \begin{split}
 D_l &=(1+r)\langle W_l O_l\rangle
                    -\langle \mathcal I_0(W_l O_l)\rangle,\\
 B_l &=\gamma\left(\langle\mathcal K\,U_l O_l\rangle
                 -\langle\mathcal I_r(U_l(qO_l))\rangle\right).
 \end{split}                                                        \tag{6}
\]
All three sources are odd, which fixes the minus in the second
line. By (2) of Index response before applying the ordinary inverse,
and (4) here,
\[
                \boxed{\quad B_l=k_l D_l,\qquad D_l\to4 .\quad}       \tag{7}
\]
The three integer pairs $(r,r_w)$ are $(5,2),(5,2),(7,4)$.
Thus one may replace $D_l$ by four for a relative $o(1)$ estimate
whenever the numerator is nonzero. No convergence rate of this
denominator relative to the tiny signal is needed. The numerator
requires the difference of the two terms with the **same**
subtractions, probes and interior field. The ordinary and pair
calibrations are additional data. The reduction to one scalar
concerns the remaining unknown for each arrow.

The same calculation with arbitrary exterior words gives a useful
zero criterion. If the lift vanishes, the two numerator readings
agree for every such exterior at every late level. Conversely one
exact discrepancy, even without (5), implies nonvanishing. This
uses the calibrated representatives of (4), not arbitrary nearby
vectors on the free lines.

## 3. The power cost of a physical test

Fix physical bases of the two diagonal cohomology lines and let
$k$ be their first lowering coefficient for $q$. Let
$J_{l,w}=M^{w-4} I_l$ on a **single** physical grade of engineering
dimension $w$. Write $c_u,c_w$ for the coefficients of the classes
of $J_{l,w_u}\operatorname{gr} e_l u$ and
$J_{l,w_w}\operatorname{gr} e_l w$ in those fixed bases. By
[Ring (5)](../overlap_adjoint_20261205/overlap_chiral_ring_relation_dec27.md)
and (3), for $x=u,w$,
\[
                c M^{-2\epsilon}\le |c_x|\le C M^{2\epsilon}.
\]
For the upper bound use the bounded section on representatives.
For the lower bound apply the normalized inverse and the bounded
retraction on a least-norm physical representative. The powers
on adjacent grades compensate the half-unit normalization of
$d_l$ and identify the diagonal kernels and images. Lower field
mixing drops out of these induced maps. The first lowering map is
natural for filtered chain isomorphisms, directly by lifting a
diagonal cycle and reading its image modulo the next boundaries.
Thus using $\gamma=u_l M^{-1/2}$ with $|u_l|=1$,
\[
       k_l=u_l M^{w_w-w_u-1/2}\frac{c_u}{c_w}\,k
           =u_l M^{-6}\frac{c_u}{c_w}\,k .                            \tag{8}
\]
The three dimension differences are all $-11/2$. In particular
\[
 \begin{array}{ll}
 k=0      &\Longrightarrow B_l=0,\\
 k\ne0    &\Longrightarrow c' M^{-6-4\epsilon}
                  \le |B_l|\le C' M^{-6+4\epsilon}
 \end{array}                                                        \tag{9}
\]
eventually. A certified absolute error $o(M^{-6-4\epsilon})$ would
suffice for an asymptotic decision. At a single level an interval
separating the numerator from zero suffices for nonvanishing,
provided the representative construction is certified. Equation
(8) with (7) fixes the complex coefficient in the chosen bases,
including its phase. No such interval or asymptotic evaluation is
available here. In particular errors of order $M^{-1+\epsilon}$
in the **numerator** could swamp the effect.
## 4. Regression

Run `python3 -I -B -W error test_np_response.py`. The
[finite checks](test_np_response.py) use a synthetic filtered
nilpotent matrix with two small pair scales, an unobserved direction,
and a second target. They include a zero lift for which omitting the
pair correction gives a false signal, and both signs of nonzero
lifts. They also check the two plateau expressions on signed integer
charges. These calculations test no limit of the physical measure.
