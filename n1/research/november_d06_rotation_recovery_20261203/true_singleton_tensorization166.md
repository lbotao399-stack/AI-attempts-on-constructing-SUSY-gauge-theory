# R166: true single-link tensorization inside an extensive strong mask

D06 Issue #300 / PR #303, Renko6626, original Wilson–Majorana.
Native ChatGPT GPT-6 Astra root. Parent 1556255a724f3fecfb8132915f79cfef0457a1c2,
frozen 496b64b7c802cf87e13431a8b22630ea45a352a2. Use the actual normalized
\(\mu_*\), R154 mask gap 199289fca28db4431575d9f1cfdf02c29449ab5c and
R165 rough conditional block estimates additive_fiber165.md
5eeca1fdf0d79ae1966631a92efb15979db4dae0. Real strong held exterior of a
no-shared-plaquette mask, \(\beta=4\log N\), all even and same strict
inner mass window. No factorization of the conditional Pfaffian,
no product law, and no signed conditional used.

**Result.** For every fixed true strong exterior, any submask \(B\)
of the edits, and every square-integrable \(f\), if desired holding all
edits outside \(B\) fixed,
\[
 {\rm Var}_{B}f \le
 \big(1+C(1+\log\beta)^3/\beta\big)
       \sum_{i\in B}\mathbb E_B{\rm Var}_{i}(f).
 \tag{1}
\]
The variance on the right is the genuine singleton conditional given
all the other currently edited variables. In particular an extensive
true conditional heat bath can be approximated with arbitrary N-power
operator accuracy by an individually exact single-link process.
This does not compare a Wilson source to a Maxwell source.

## 1. Overlapping variance splitting

Every submask of an already strong mask is strong uniformly on all
choices of the other edited variables. This uses the no-shared-plaquette
property: its Wilson staples read only the originally held complement.
Thus both the near block angle \(CH/\beta\) and the rough L2 distant
angle
\[
 C(H/\beta)^2 e^{-c(d-2R)/\beta^2},\qquad H=C(1+\log\beta)^2,\quad
 R\le C\beta^2\log\beta ,
\]
from R165 apply inside every parent fiber without new bad events.

In the true conditional on a parent \(B\), take two (possibly overlapping)
children \(B_1,B_2\) that cover \(B\). Their complements
\(C_i=B\setminus B_i\) are disjoint. Let \(Q_i\) denote projection onto
centered functions of \(U_{C_i}\) inside the conditional Hilbert space.
If the maximal correlation between \(C_1\) and \(C_2\) is at most \(\rho\),
the sum map from their centered ranges has norm squared at most \(1+\rho\):
its diagonal terms are the two squared norms and the cross term is at
most \(2\rho\) times their product. Therefore \(Q_1+Q_2\preceq(1+\rho) I\)
on the centered space, and exactly
\[
 (1-\rho){\rm Var}_{B} f
 \le \mathbb E_B{\rm Var}_{B_1} f+\mathbb E_B{\rm Var}_{B_2} f. \tag{2}
\]
A child variance is conditioned on the rest of the parent and the
original exterior. A trivial complement contributes the zero range.
This argument deals with the exterior complements, not independent child
measures. The conditional tower recovers exactly the same global
singleton variances after every substitution.

## 2. Rectangles, random overlap and the small terminal cells

Start with a rectangular torus roster (allow the whole torus), intersected
with \(B\); the sites of an arbitrary submask are simply holes in that
roster. Use link bases as spatial anchors, and enlarge \(R\) by a fixed
offset for incidences. At each large rectangle split a longest side of
length \(L\ge L_0=\lceil\beta^{10}\rceil\).
Set \(w=\lfloor L^{1/2}\rfloor\). If this is a proper interval, cut
uniformly among its middle third and overlap the children by \(w\)
cells on each side of the cut. Any point belongs to both children with
probability at most \(Cw/L\), independent of the positions of active
links. The two child complements are separated by \(2w-O(1)\) through
the cut. Every proper interval seen here is at most \(3N/4\); the
other route around the torus has length at least \(N/4\).
If the interval is the whole cyclic side, use opposite cuts with
a uniformly translated pair of cut locations; the children are the
two semicircles extended by \(w\) at both ends. The complement gap is
now at least \(2w-O(1)\) through either cut, and the same
per-site overlap probability bound holds. At large \(L\) all child
lengths in the split direction are at most \(3L/4\).

If (1) with bound \(C_{\rm child}\) is available for every child of the
current scale, apply it in the true child conditional in (2), integrate
and average over the cut. Uniform multiplicity gives at most
\((1+Cw/L)/(1-\rho_L)\) times \(C_{\rm child}\) on each original singleton
variance. To see that the product stays small, bucket largest lengths
between \(L_j=(3/4)^jN\) and \(3L_j/4\). Along a descending path at most
four cuts in each bucket are needed, since each cut removes one
coordinate from the current bucket and no other length increases.
Equivalently use a monotone bound which multiplies the worst factor of each
length bucket once for each coordinate whose current length reaches that
bucket. Shrinking the selected side by \(3/4\) removes at least its current
bucket from the product, uniformly over the random cut. This justifies using
the same child envelope before averaging, without a cut-dependent choice of
singleton weights. The sum of \(w/L\) over these factors is \(O(L_0^{-1/2})\), a
geometric sum dominated by the smallest large lengths. The worst
\(\rho_L\) is \(C(H/\beta)^2\exp(-c'\beta^3)\) for large \(\beta\),
since \(w\ge c\beta^5\) and \(R=O(\beta^2\log\beta)\). There are
\(O(\log N)\) large levels. Hence their total loss is
\(1+O(\beta^{-5})+\mathrm{sp}\), where sp beats every fixed power of N.

In the terminal rectangles, all sides are at most \(L_0\), so there
are at most \(4L_0^4=O(\beta^{40})\) editable links. Bisect the
remaining set into disjoint cardinality halves, with no duplication.
Use the R165 near bound \(O(H/\beta)\) in (2) for each exact conditional
split. The depth is \(O(\log\beta)\) and ancestors' exterior values
can be fixed arbitrarily within the original strong fiber. The
terminal tensorization constant is at most
\((1-CH/\beta)^{-O(\log\beta)}=1+O((1+\log\beta)^3/\beta)\).
Combining the scales proves (1). No uniform sum of absolute
mixed Hessian entries or a product comparison in increasing dimension
is needed.

## 3. Exact singleton dynamics supplies a deployable marginal

Within a true strong mask \(B\), run the exact singleton conditional
kernels \(P_i\) with independent rate-one clocks. Its continuous-time
loss \(L_B=\sum_{i\in B}(I-P_i)\) is self-adjoint and its form is the
right side of (1) without the prefactor. Thus on centered tests the
gap is at least \(1-O((1+\log\beta)^3/\beta)\). The invariant law is
the original **true** conditional, not a truncated endpoint law.
For \(\tau=C_A\log N\), replacement of the full-mask projection \(P_B\)
by \(K_B=e^{-\tau L_B}\) is accurate in L2 operator norm to \(N^{-A}\)
for arbitrary fixed \(A>0\); the expected number of singleton draws
is \(\tau |B|\). Use the original exact \(P_B\) on weak exteriors,
selected by the held variables. The global replacement is thus
Markov, self-adjoint positive, leaves the actual law invariant,
and \(K_B\succeq P_B\), since constants are fixed and centered modes
have nonnegative heat multipliers.

After averaging the appropriate genuine masks and chart choices,
\(0\le A_{\rm approx}=I-K_{\rm avg}\preceq A_{\rm exact}=I-P_{\rm avg}\)
and \(\|A_{\rm approx}-A_{\rm exact}\|\le N^{-A}\).
Powers differ by at most \(M N^{-A}\) and full unmarked heat by at
most \(t N^{-A}\), by contractive telescoping or Duhamel. In R165's
co-adapted endpoint proof one can instead use precisely this
*specified* actual marginal kernel (individually stationary
marginal starts and its correct conditional law given joint past).
The directional movement term costs at most the original actual
energy by domination, including when using chartwise trimmed forms.
The Maxwell side may keep its exact kernel. A pairing of singleton
clocks is now available to try to preserve the real neutral source,
not yet a proof of that terminal mismatch. No transfer of a marked
operator derivative or assertion that an approximate marginal is
literally the original instantaneous projection.

