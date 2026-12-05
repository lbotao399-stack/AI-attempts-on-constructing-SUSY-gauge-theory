# Massless box comparison from the original source columns

Issue #305, task `overlap-adjoint-20261205`, route `adjoint_overlap`, C14.
Input main: `5a620493a0e5f4989ec6ce00855f7a285c111afc`.
Human operator: Li Botao. Derivation: ChatGPT GPT-6 Astra Pro,
`/root/source_closure`, internal AI research contribution.

The [earlier box theorem](massless_box_source_normalization.md) requires a
uniform bound for the whole inverse of the reference massless Dirac operator.
On fibers preserving the original averaging paths, the following proof replaces
that requirement by bounds on the original source columns and local marked
columns. The complete fine Pfaffian and complete terminal algebra are retained.
This is a conditional theorem; it does not assert a positive lower probability
for its exterior class.

## Statement on the original conditional Haar fiber

Use the original thermal family `N=32b`, `b=3^j`, and retain `D`, `H`, `Q_b`,
`c_b=(1-b^{-1})/2`, `t=(bc_b)^{-1}`, `r=12·32^4`, `p`, and `T_b` from
[the zero-mass comparison](charged_fillings_vacuum_units.md). Thus

\[
p(U)=|\det D(U)|^{1/2},\qquad
T_b(U)=c_b^{r/2}
 |\det(D(U)+tQ_b(U)^*Q_b(U))|^{1/2}.
\]

Choose a nonwrapping closed box with `L` elementary edges on each side,
`1≤L<b`. Fix its boundary edges, every edge outside it, and every edge of the
actual terminal averaging trees. Any subset of the remaining internal edges
may vary with its original product Haar measure. In particular `Q_b` is
identical on the entire fiber. Extra frozen edges are allowed. The original
gauge factor, including every affected plaquette and its full coefficient, is
included in the conditional integral.

Fix `A<∞`. Assume that this exterior has a supported reference `U_0` with
invertible `D(U_0)` and

\[
\begin{aligned}
\|D(U_0)^{-1}Q_b^*\|&\le Ab,\\
\sup_{\substack{e\text{ in the closed box}\\z\in\Gamma}}
\|D(U_0)^{-1}\mathrm{chir}(z-H(U_0))^{-1}P_e\|_{\rm HS}&\le A,\\
E_{\rm box}(U_0)&\le c_A L^{-8}/4.
\end{aligned}                                                     \tag{1}
\]

Here `Γ` and `P_e` are exactly the Wilson contour and endpoint columns in
the earlier marked-column statement; no new spectral restriction is made.
The positive `c_A` is chosen below, independently of `L`, `b`, and the exterior.
There is **no** bound on `\|D(U_0)^{-1}\|` in (1).

If `β/log N` stays in a fixed compact positive interval and

\[
L^{12}\log\beta=o(\beta),
\]

then, uniformly over exteriors satisfying (1),

\[
\int T_b\,d\mu_{\beta\mid\mathrm{ext}}
\le C_{A,r}\int p\,d\mu_{\beta\mid\mathrm{ext}} .                 \tag{2}
\]

The same statement bounds the absolute integral of every terminal word with
any fine gauge spectator of modulus at most one, by the fixed algebra constant
in [terminal_normalization_equivalence.md](terminal_normalization_equivalence.md).
The numerator integrates all fillings, including outgoing exact zero modes and
all their source saturation sectors. Where the unaffected gauge factors are
positive, the denominator in (2) is positive. Where they vanish, both raw
integrals vanish.

The exterior class in this statement is measurable at each finite cutoff.
Intersect the reference conditions with `\|D(U_0)^{-1}\|≤k` and with every
original positive collar factor at least `1/k`, for an integer `k≥1`.
These sets are compact on the closed admitted finite link space: the first
condition is equivalently `s_min(D(U_0))≥1/k`, and all inverse-column tests
are continuous there, including their supremum over the compact contour.
Restricting a reference to its frozen edges maps each such compact set to a
compact set of exteriors. Their countable union is Borel and contains exactly
the qualifying exteriors with positive gauge-weight reference. Every such
reference has some finite whole-inverse norm, but no common bound on `k` is
assumed or used in (2). Exteriors with zero unaffected weight already obey the
raw zero-integral statement above.

## The source lift needs only the stated columns

Write `L_0=D(U_0)+tQ_b^*Q_b`, using the original lifted operator notation.
The overlap circle gives

\[
\operatorname{Re}D(U_0)^{-1}=1,
\qquad
\operatorname{Re}[1+tQ_bD(U_0)^{-1}Q_b^*]=(1+t)1.
\]

Consequently the latter matrix is invertible with inverse norm at most
`(1+t)^{-1}`. The exact finite-rank inverse identity is

\[
\begin{aligned}
L_0^{-1}
={}&D(U_0)^{-1}\\
&-tD(U_0)^{-1}Q_b^*
 [1+tQ_bD(U_0)^{-1}Q_b^*]^{-1}Q_bD(U_0)^{-1}.
\end{aligned}                                                     \tag{3}
\]

Applying (3) to each of the original marked columns in (1), and using
`\|Q_b\|=1`, gives the explicit bound

\[
\begin{aligned}
\|L_0^{-1}\mathrm{chir}(z-H(U_0))^{-1}P_e\|_{\rm HS}
&\le A\left(1+\frac{Abt}{1+t}\right)\\
&=A\left(1+\frac{2Ab}{b+1}\right)
\le A(1+2A).
\end{aligned}                                                     \tag{4}
\]

Sylvester's identity, with the original positive Pfaffian orientation, gives

\[
\begin{aligned}
\frac{T_b(U_0)}{p(U_0)}
&=c_b^{r/2}
 |\det[1+tQ_bD(U_0)^{-1}Q_b^*]|^{1/2}\\
&\le(c_b+A)^{r/2}
\le(1/2+A)^{r/2}.
\end{aligned}                                                     \tag{5}
\]

For any supported filling `V`, the averaging map has not changed. The contour
identity in the earlier zero-mass comparison, now using (4), therefore proves

\[
\|L_0^{-1}[D(V)-D(U_0)]\|_1\le C_A L^4,
\qquad
T_b(V)\le T_b(U_0)\exp(C_A L^4).                                  \tag{6}
\]

The determinant inequality used here is
`|det(1+B)|≤exp(\|B\|_1)`; it does not require the outgoing matrix to be
invertible. In (6) the full `D(V)` and its full determinant are used.

## Low energy controls the raw variable links

The terminal paths in
[the actual composed block](uv20_exact_blocking.md), and the tree induction in
[fixed_block_data_charge_insertion.md](fixed_block_data_charge_insertion.md),
have an additional elementary property: the root-to-site path is coordinatewise
nondecreasing in its terminal cell. Each ternary digit contributes positive
coordinate steps. Concatenation preserves this property.

Every site inside the box can therefore be connected to its boundary by
**frozen terminal-tree edges**, with length at most `5L`. If the terminal root
is outside the box, follow the reversed root path until its first boundary
visit; its length is at most `4L`. If the root is inside, the reversed path to
it has length at most `4L`; append its first forward coordinate axis to the
upper box face, of length at most `L`. This axis exists inside the terminal
cell because `L<b`. All steps before the final boundary vertex stay in the box.

For a variable edge, join both endpoints to the boundary by these frozen
paths and join their boundary endpoints by a boundary path of length at most
`8L`. This makes a closed walk of length at most `18L+1≤19L`. Every edge of
that walk except the selected variable edge is frozen. The walk may retrace
edges, which does not affect the following product identity.

Fill the walk by elementary squares inside the box. Moving each signed step
through the fixed-order coordinate paths from a corner uses at most `4L`
squares per step. Thus at most `76L^2` faces, counted with repetitions, suffice.
Telescoping the ordered unitary products bounds the chord of its holonomy by
the sum of these face chords. If both fillings have box energy at most
`\epsilon`, every face chord is at most `\sqrt{2\epsilon}`. Since the other
links on the walk are identical, for each variable edge

\[
\|V_e-(U_0)_e\|
\le152\sqrt2\,L^2\sqrt\epsilon
\le216L^2\sqrt\epsilon.                                          \tag{7}
\]

This estimate is in the original frames. No change of the conditional
integration domain or of `Q_b` is used.

The marked contour bound (1), the number of variable edges at most `CL^4`,
and (7) give

\[
\|D(U_0)^{-1}[D(V)-D(U_0)]\|
\le C_A L^4\sqrt\epsilon.
\]

Choose `\epsilon=c_A L^{-8}`, with `c_A` small enough that the right side is
at most `1/2` and that these low-energy faces lie in the positive collar.
Then the ordinary inverse identity, applied only to the original source
columns, gives

\[
\|D(V)^{-1}Q_b^*\|\le2Ab,
\qquad
T_b(V)/p(V)\le(c_b+2A)^{r/2}\le(1/2+2A)^{r/2}.                    \tag{8}
\]

This bounds the low-energy part of the numerator by the right side of (2).
It makes no assertion about the norm of `D(V)^{-1}` on other input columns.

## The entire remaining conditional integral

Restrict the vacuum denominator to raw link balls of radius `β^{-1/2}` around
`U_0` on every variable edge. Its relative Dirac norm is at most
`C_A L^2/\sqrt\beta`, and its trace norm at most `C_A L^4/\sqrt\beta`, by the
same marked estimate. The former is eventually below `1/2`. The logarithm
series therefore bounds its vacuum Pfaffian below by
`p(U_0)exp(-C_A L^4/\sqrt\beta)`.

The original product Haar cost has negative logarithm at most
`CL^4(1+log β)`. The ratio of the positive collar weights costs at most
`CL^4`. The Wilson-exponent change on the denominator balls is at most

\[
C\sqrt{\beta L^4E_{\rm box}(U_0)}+CL^4.
\]

These are the same gauge and Haar estimates as in the earlier box theorem;
all frozen extra edges only reduce the number of integrations. On the remaining
numerator event `E_box>\epsilon`, the Wilson-energy difference from `U_0` is
at least `3c_A/(4L^8)`. Combining (5), (6), and the lower denominator gives

\[
\frac{\displaystyle\int_{E_{\rm box}>\epsilon}
               T_b\,d\mu_{\beta\mid\mathrm{ext}}}
     {\displaystyle\int p\,d\mu_{\beta\mid\mathrm{ext}}}
\le(1/2+A)^{r/2}
\exp\!\left[
-\frac{3c_A\beta}{4L^8}
+C_A(1+L^4\log\beta)
+C\sqrt{\beta L^4E_{\rm box}(U_0)}
\right].                                                        \tag{9}
\]

The ratio of the last positive term to `β/L^8` is at most
`C_A L^6/\sqrt\beta`. Both positive errors are smaller than the negative
term eventually under the displayed width condition. Equations (8) and (9)
prove (2).

## The local-energy part has an actual high-probability estimate

There is a probability input available independently of any inverse estimate.
Choose the lower corner of the box uniformly from the `V=N^4` fine sites,
independently of the full terminal-source law. The law itself need not be
translation invariant. A closed box has exactly `L^2(L+1)^2` plaquettes of
each positive orientation. Counting each oriented plaquette across all
periodic translations gives the exact identity

\[
\frac1V\sum_{x\text{ fine sites}}E_{\rm box+x}(U)
=L^2(L+1)^2\frac{E(U)}V .                                        \tag{10}
\]

On the running family of [running_energy_law.md](running_energy_law.md), Git
blob `20fe06fb65aa402b32c2b054694b8c9aaf9596ec` at the input main above, its
proved terminal mean bound is
`β\langle E\rangle/V≤9/2+Cβ^{-1/80}`. Markov's inequality in (10) yields

\[
\mathbb P_{\rm top,\,x}
 \left\{E_{\rm box+x}>\frac{c_A}{4L^8}\right\}
\le\frac{18+4C\beta^{-1/80}}{c_A}
       \frac{L^{10}(L+1)^2}{\beta}.                               \tag{11}
\]

The probability that the chosen box wraps in the fixed fundamental coordinates
is at most `4L/N`; discarding these choices adds only that amount. Thus the
energy and nonwrapping parts of the reference test have probability tending to
one, under the **original massless complete terminal law**, for the stated
widths. At each field (10) also bounds the fraction of translations failing
the energy test; applying Markov a second time gives the corresponding
probability bound for that fraction, with the right side of (11) divided by
the chosen positive fraction threshold.

This controls the energy of the sampled actual filling. It does not imply
that its `D` is invertible, bound the columns in (1), or produce a neutral
reference when the sampled field has nonzero index. Those are separate parts
of the exterior requirement. Equation (11) therefore isolates a genuinely
controlled part of that requirement without claiming the missing probability.

## Exact scope of the extension

On this class of original fibers, the preceding full-inverse hypothesis
`\|D(U_0)^{-1}\|≤AN` implies the first line of (1), after replacing `A` by
`32A`. The new proof uses only (1). A full inverse can diverge on other
directions while every column used in (1) remains bounded. The finite algebra
check below exhibits precisely this distinction while retaining those other
directions in every Pfaffian. It is not a claim that its abstract matrices are
actual gauge configurations.

Integrating (2) over any measurable set of these exteriors gives the same
vacuum-normalized bound on that set. A cutoff-independent positive lower
probability of this enlarged exterior class under the original terminal law
would imply the full fixed-resolution bound. Its probability, and the
unrestricted complement, are not controlled here. In particular neither C14
nor C18 is closed by this conditional extension.

Finite replay: [check_source_columns_box.py](check_source_columns_box.py).
The exact checks test the column identities, noncommuting determinant and
Pfaffian identities, visible and invisible outgoing kernels, and the frozen
tree paths used in (7). They do not evaluate the gauge integral in (2).
