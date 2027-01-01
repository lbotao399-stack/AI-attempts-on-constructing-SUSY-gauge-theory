# Which force survives in the weighted one-contact measurement?

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. Use the fixed-ratio and common physical
inputs of [Integrated contact](integrated-contact.md), including
the original marked integration with spare cover units. We separate
the three parts of (1) there **in that particular bare variation**.
We do not vary the coupling fit, the position weights or the
mass normalization. A change of integration-by-parts representative
can change an allocation among terms.

## 1. The three terms

At the original regulator use the three summands
\[
  X_j\log W_{\rm Wilson}
       =\frac{\mathsf b}2\sum_{p\ni j}X_j\operatorname{Tr}U_p,
  \qquad \sum_{p\ni j}\frac{X_j w(U_p)}{w(U_p)},
  \qquad \frac12\lambda^T C(X_jD)\lambda                         \tag{1}
\]
in the density derivative, with $\mathsf b=\beta_{\rm bare}$
of [AP (1)](../overlap_adjoint_20261205/overlap_antiperiodic_common_dec25.md)
and $w$ the convolution in
[Gauge §1](../overlap_adjoint_20261205/gauge_weight.md).
The second expression is always multiplied by the original
weight and extended through its zero. Denote the three integrals
of Integrated contact (2) by $\mathcal I_W,\mathcal I_w,\mathcal I_D$
in this order. For every fixed $k$ and the weights specified there,
\[
   \boxed{\qquad
        \mathcal I_w,\mathcal I_D\ \longrightarrow 0,\qquad
                       \mathcal I_W\longrightarrow \xi^k .
          \qquad}                                                   \tag{2}
\]
The first two limits already hold at each sufficiently large
fixed period as the cutoff is removed. Their constants may
depend on the period. The last is in the ordered sense. Thus
in (7) of [Sector harmonics](sector-harmonics.md) one can use
$-\lim\mathcal I_W$ for the single secondary coefficient.
The overlap operator remains in the entire original law
including its zero modes. Only its explicit differentiated
term in (1) has been removed.

## 2. Projection before the marked estimate

Write $d=2k$, so the sector is $\nu=-2d$. Put
$A=v_{\alpha,y;j}J_{\alpha',y}/g^2$ in the appropriate order.
Both letters of $A$ have minus chirality by the spin blocks
of [Index contact §2](index-contact.md). Its coefficient is
bounded by a constant times a local clover. The $g^2$ in
the link velocity has canceled. Put $P_j=\lambda^T C(X_jD)
\lambda/2$ and let $U$ be the product of the $d-1$ remaining
minus mass marks. We can write $A P_j U$ since $P_j$ is even.
Apply the full inverse contraction and integer projection
[Signed charge (1)](signed-charge.md) before estimating any
term. The surviving words in centered letters automatically
select the sector, so the marked bounds apply to the original
law with all its sectors.

* For the collar term there are exactly $2d$ letters, all
  negative. Use the centered word with no deletion.
* For the overlap term there are $2d+2$ letters. The mixed
  chirality part of $P_j$ must keep every letter, and the
  same-sign parts need exactly one same-sign deletion of
  their sign. No other term has the required charge.
  Keep as a single centered mark at $y$ the four-letter term
  and all deletions internal to $A P_j$. These have integer
  charge $-2$ on that mark. The other marks have their usual
  two centered letters.
* A deletion involving a mass spectator and leaving $P_j$
  intact gives zero. Only the minus-minus part of $P_j$
  could occur. In fact all remaining letters must then
  saturate the negative kernel. In bilinear form on that
  kernel $C(X_jD)$ vanishes. To verify this use the unitary
  $U_H=2D-1=\Gamma\operatorname{sign}H$. For a negative
  zero mode, $\operatorname{sign}H$ is $+1$. The derivative
  of this involution has zero restriction between two
  $+1$ vectors by differentiation of its square. The
  factor $\Gamma$ acts by a sign on the left, and the
  conjugate vector for the $C$ pairing stays in the same
  kernel by quaternionic reality. This proves the vanishing
  without a differentiable choice of zero-mode basis.
  Equivalently an intact $P_j$ can be moved past the deleted
  pair with even parity before this restriction. An extra
  kernel gives zero by degree in these deleted terms.
* Only deletions joining a letter of $P_j$ to a mass mark
  remain to be estimated separately. They are treated in §4.
  Deletion signs inside the single marked expression are
  those of the full inverse contraction. Our estimates allow
  each of its finitely many patterns with either sign.

This distinction is necessary. Applying a mass estimate to
an unprojected product with one mass deletion could leave
a free unweighted sum over a whole volume of sites.

## 3. The distinguished marked entry at fixed period

Set $t_N=x_N^{-1/2}\exp((\log\log x_N)^2)$. After dividing
the single mark at $y$ of §2 by $t_N$, its raw stencil costs
are bounded at the fixed-ratio start, with a summable support
tail. The assertion applies separately to the collar force
and to the centered overlap terms. Here are the details needed
to use the marked bounds.

1. On good arguments the clover in $A$ costs $C t_N$,
   including the six scaled derivatives of
   [Components §1](../overlap_adjoint_20261205/overlap_occupied_components_dec24.md).
   At order zero use the four plaquette chords, and every
   positive derivative carries at least one scaled variation.
   The remaining link factors on the local stencil are bounded.
   On a failed chart the value bound loses at most $C/t_N$
   after division, paid by the incident failed flag as in
   [Contact limit §1](contact-limit.md).
2. For the collar multiply the differentiated face by its
   supplying weight before taking a bound. On the fixed good
   neighborhood $w$ is positive with bounded logarithmic
   derivatives of the required orders. On failure the cost of
   the face in reference units is at most
   $C\exp(-\mathsf b(2-\operatorname{Tr}U_p)/2)$ by
   [Multiple start (3)](../overlap_adjoint_20261205/overlap_breaking_multiple_start_dec28.md).
   The chord exponent is unchanged. Use the same flags and
   first incident failure assignment as for the ordinary
   mark, retaining both the root and the face support. This
   face argument does not use an increasing block ratio.
3. For $X_jD$ use the grouped block expansion of
   [Breaking Lemma 1](../overlap_adjoint_20261205/overlap_schedule_breaking_dec26.md)
   with fixed derivative order through six. The underlying
   expansion uses the gapped sign on the original collar.
   The differentiated block anchors a chain at the varied
   link. With $n$ blocks, summing both ends and the choice
   of differentiated block costs $C(1+n)^C e^{-\gamma n}$
   for fixed $\gamma>0$, by the two anchored half-chain
   sums of that proof. This includes the trace in an internal
   deletion. Keep the chain of fixed balls as support even
   when an endpoint is deleted. The cover costs at most
   $\exp(C+C n/b_N)$ since the balls follow a path of
   length $O(n)$ in mesh units. Fixed moments of the radius
   and the number of possible roots hitting a fixed site
   cost only further powers of $1+n$. Thus one has summable
   costs with any required fixed spare cover after the
   delay. The bound on values at failure uses the same
   block truncations and the assigned first failed flag.
4. At most four raw slots occur at this one mark. They are
   on the third ordered list of
   [Fixed marks §2](../overlap_adjoint_20261205/overlap_order_marks_dec26.md);
   a two-slot deletion only restricts their sums. The
   conversion to the fixed spin unit costs a constant since
   $h$ is fixed in this integration. Each retained stencil
   with all its coefficient indices contracted is an even
   gauge singlet with charge two modulo four and therefore
   has no scalar reading alone. With the source at its
   anchor it satisfies the raw hit and open end estimates:
   the term containing this mark uses the summed bound
   in 1–3, other raw inputs have the original mass costs,
   and the anchored hit sums only add the radius powers
   already allowed in 3. This uses the raw argument before
   resolving its coordinates. In particular a bound on an
   open color coefficient after gauge averaging would not
   suffice. Apply the linear and multiple marked bounds of
   [Local (1)–(2)](../overlap_adjoint_20261205/overlap_division_local_dec24.md)
   and [Connected (2)–(3)](../overlap_adjoint_20261205/overlap_division_connected_dec24.md).
   Constants at the **first** step can depend on the fixed
   block ratio and slot unit. After this step the entries
   are ordinary arrays. No vanishing dimension-three
   reading at the first output is used.

To spell out the scale summation, keep one factor $z$ on
each mark including the distinguished one. We continue with
the $t_N$ divided out. Write $B$ for the fixed block factor.
At the first output the linear estimate just needs
$C_{B,h} b_N^*$ in the notation of Contact limit §1, since
$z$ differs from $b_N^*/h^2$ by a bounded factor. At every
later level split the charged constant-test reading by the
two mass columns and transport the remainder with the
$B^{-9/10}$ gain of that proof. The reading is independent
of the parent by joint translation of the whole anchored
stencil and the charge block is the same. Ordered products
of the normalized charged matrices on every interval are
bounded by the running estimate used there. The remainder
therefore sums geometrically in units $b_s^*$, giving
the same bound $p_s a_s/x_s$ as in
[Marginal mass (5)](marginal-mass.md) per root on the
fine levels, with $p_s=x_s^{o(1)}$.

Run the raw recursion with independent square-zero variables
and no initial mixed term. For a set of $j\ge2$ labels,
both the nonscalar and the newly emitted scalar cost at most
$p_s(a_s/x_s)^j$ per root as in Marginal mass (6). The same
proof works up to any fixed $d$: the proper-subset forcing
uses the previously proved bounds, and the same-set linear
part, with the preimage count, still costs $CB$ on the
whole numerical evaluated array by Connected (2). Its
geometric ratio after scaling is at most $CB^{-1}$.
Only the polynomial $p_s$ and fixed prefactors have to
increase. The highest step with the raw inputs need not
be iterated. This argument uses the same fixed-ratio
choice as Marginal mass, with fixed $d$ in the multilinear
estimate. Scalar terms with odd $j$ vanish by charge.

When evaluating on the full test $T$, keep the original
test arguments of each emitted scalar until evaluation.
At fixed period this test is a finite sum of tensor products.
Every emitted pair scalar can use the factor
$D_{il}=1-\cos(p\cdot(x_i-x_l))$ or its finite average on
that very pair. At a common point in the support subtract
the values of the two real phase components in the squared
chord formula. Each difference costs $C_L(1+n)^C b_s^C a_s$
in the scaled test norm, at cover $n$, exactly as in
Marginal mass §1 for a linear slope. This follows by the
bounded first derivatives, keeping the other Fourier
factors on their own slots. The support retains the
descendant test arguments even at a long chain. Different
emitted pair blocks are disjoint in labels, so the gains
are simultaneous: first expand all factors between blocks
in Fourier products, then the squared chords inside the
pairs. Summing the roots costs $O_L(a_s^{-4})$. Thus each
pair costs $C_L p_s x_s^{-2}$ per level, and $j\ge4$ costs
$C_L p_s a_s^{j-4}x_s^{-j}$. All sums converge. Remaining
terminal entries at the fixed period have the absolute
bound of Marginal mass §1 with the original denominator.
There are only finitely many partitions at each tested order.
Restoring $t_N$ gives an $O_{L,d}(t_N)$ bound on both
contributions treated here.

## 4. Deletion at another mark

For a deletion joining $P_j$ to the mass at $y_i$, that site
must be one endpoint of the kernel of $X_j D$ by the onsite
contraction. For a chain of length $n$ the points $y_1,y_i$,
the other endpoint and the two letters of $A$ are all within
$C(1+n)$ mesh units of the anchor. There are four remaining
negative letters in this group and $d-2$ ordinary mass marks
elsewhere. Use the absolute chain bound without dividing by
$t_N$. The four letters at any prescribed coordinates are
bounded in the saturated coefficient by a sum of ordinary
positive two-mark coefficients with both sites inside this
same distance from the anchor, with the unchanged spectators.

Here is one verification. Expand the positive spectators into
quaternionic rank-one forms and use their orthogonal complement
as in [Cubic link §3](cubic-link.md). A dependent tuple gives
zero. On the remaining two quaternionic lines stack all
site restriction maps needed for the four letters. The
modulus of the selected complex minor is bounded by the
square root of the complex Gram determinant by Cauchy–Binet,
hence by the Moore determinant of the sum of the site
compressions. Polarizing this last square gives the asserted
positive bound, allowing repeated sites. Include the common
spectator volume and reduced Pfaffian. The bound is valid
also if there were more zero modes, since then the deleted
coefficient vanishes.

In replacing $y_1,y_i$ by those two mass sites use
Integrated contact (7) on every edge except $\{1,i\}$,
with the error now $C_L(1+n)^2a^2$. The edge $\{1,i\}$
itself costs at most that error by proximity. Thus every
term is missing at least one edge and has a factor $a^2$
per missing edge. Summing over the old anchor and the
endpoint at fixed new sites loses at most $C(1+n)^8$.
One can use the uniform per-coordinate chain bound and
sum over a polynomial number of old and new coordinates
in this ball. All powers are absorbed by the exponential.
The normalized remaining integrals are bounded as in
Integrated contact §3 by a fixed sum of
\[
                      C_{L,d}\, [a^2(1+\lambda)]^j ,
                       \qquad 1\le j\le\binom d2 ,
\]
where $\lambda=2c/V_{\rm box}$ now denotes the scalar in
[Volume law (1)](volume-law.md). In fact this is
$O_{L,d,\epsilon}(x_N^{-2+\epsilon})$ for every $\epsilon>0$
by splitting the geometric sum in Integrated contact §2
at $s=N/2$. This last estimate only needs
the upper bounds on the fixed Fourier bands after scalar
removal, at each sufficiently large selected period. The
limsup bound of Sector harmonics (4) supplies these.

Together with §3 this proves the first two limits in (2).
The identity (4) of Integrated contact then determines the
third in the ordered limits. In particular we have not
estimated the Wilson term by deleting the derivatives on
the other two densities pointwise. There is no assumption
of small inverse propagators on individual gauge configurations.

[Tests](test_np_force_split.py) check the charge bookkeeping,
the derivative restricted to a zero space, the minor bound
and the powers in the scalar sums.
