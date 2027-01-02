# Weaker charged-column envelope for the original moving-observer probability

This is a scoped reduction of the required actual marked source. It
does not supply that source, discharge canonical Running (1), or award
a score. The reference family, physical mass, root weights, and
unmarked fit remain identical to the corrected physical construction.
The ordinary mass variable is the one in TILT-ALL-DEGREES.md.

## 1. An envelope sufficient for this downstream argument

Fix the original final constant plateau, ratio L, terminal stop s and
period d. Use y=x_N=x_s+(N-s)c_L, a=a_s L^(s-N),
u=ceil(N^theta), v=ceil(sqrt(u)), rho=L^(-v), with 0<theta<1.
Then y is comparable to N eventually,
log(1/a)=(N-s)log L+O(1), log(1/rho) is comparable to N^(theta/2),
and S_y=exp((log log y)^2). Allow bounds

    F_N=exp(C(1+log(1+N))^K)

for fixed positive C,K, increasing them only a fixed number of times.
This class includes all fixed polynomials and is closed under fixed
products, sums (up to increasing C), powers and finite root sums with
polynomially many terms. No iteration of an arbitrary F_N per RG step
is permitted. For any fixed b,c>0 and M<infinity, the products

    F_N rho^b,
    F_N rho^(-M) L^(-c u),
    F_N rho^(-M) a^b,
    F_N exp(-c S_y^2)

are rapid (smaller than every prescribed inverse power of N eventually).
Indeed their logarithms are, respectively, bounded above by
-C_b N^(theta/2), -C_c N^theta, -C_b N, and -C_c S_y^2
for suitable fixed positive constants and sufficiently large N.
The last follows from log(S_y^2)=2(log log y)^2, which eventually
exceeds K log log N+O(1). In particular the first three can absorb
an additional fixed polynomial, and the third can absorb any fixed
subfraction of the power a^b. It is the *products* that decay, not F_N.

For this purpose only, suppose the genuine normalized charged pair
transport through the actual complete selected corrected source admits
a per-stage amplification at most

    ||M_j|| <= 1+C (1+log(1+j))^k/(1+j),

in its physical L^3 units, including the wrong-orientation contribution
and bounded anchored zero-reading normalized column. There is one fixed
first raw multiplier. More generally an additional nonnegative summable
sequence in this bound is allowed. The product on every unfinished
interval [j,N] is then bounded by F_N, since
log(1+t)<=t for t>=0 and the sum of (1+log(1+j))^k/(1+j) through N
is O((1+log(1+N))^(k+1)); an integral or dyadic decomposition proves this.
This assumption is weaker than the precise beta_N/beta_j product
(and summable error in its logarithm) in Probe(2). It still requires
genuine same-source actual corrected marked transport. A bound by
C_J L per step on the physical dimension-three column, an uncontrolled
O(g) term, or an arbitrary polynomial-in-j multiplier error does not give
this F_N bound.

For the pure physical constant mass at radius 2rho it suffices for the
per-anchor degree-one cost h_j<=F_N (2rho) a_j. The source norm is still
the original actual degree-uniform ordinary mass norm. Under its true
connected multilinear bound and the same fixed pre-L constants, replace
P_N by F_N throughout §§2–4 of TILT-ALL-DEGREES.md. The nonlinear
G_j recursion is unchanged, because 16p h_s tends to zero after any
fixed products of F_N. The pure mass extraction and denominator cost
F_N rho; a geometric sum cannot multiply F_N independently at each step.
The original tilt birth u_0 costs polynomial times exp(-c S_y²), still
small under every fixed F_N increase. The scalar with X still has
positive mass degree and a fixed assigned root. The identical recurrences
give total positive-degree X source mass <=F_N rho a and hence

    E_m Z_B <= F_N,
    E_m[Z_B ||fK_m||²] <= F_N .

The actual pair identity divides only by the positive physical m=a rho,
with the same compensated unmarked sea denominator. There is no
fieldwise division by a massless Pfaffian. All assumptions about actual
marked primitive and complete selected source remain.

## 2. Exactly where this weaker bound suffices

Use MovingObserver/concentration.md with original low height
h=a^(511/512). The fixed-root expectation of the hot-face trace M
is <=F_N a^(3/256); Markov at M>a^(1/256) gives
F_N a^(1/128). Thus for sufficiently large N it is <=a^(1/192)
after using the geometric decay margin, and the unchanged conclusion
simultaneously controls every low vector on the event. The equality
of the actual microscopic source and true inverse row is retained.

In MovingObserver/history.md (1), the original deterministic enlargement
has polynomial many faces, and k=ceil(A y^(2chi)), delta0=y^(-chi).
Here k delta0^2>=A, z/y tends to 9/11, and the exponent from the same
bare tilt is <=-c A y. Since log F_N=o(y), the fixed A can still be
chosen to beat 6 log(1/a) with margin; the volume sum and original
discrepancy estimate (2) give the same all-box event. No change to the
native nonlinear predictor nor its physical conditioning is made.
Intersecting with the hot trace event gives probability complement
<= a+F_N a^(1/128) <=a^(1/256) eventually, same as the original
MovingObserver conclusion.

The angular estimate on this good event is deterministic and unchanged.
It uses the absolute hot-trace threshold a^(1/256), not the polynomial
moment itself. In particular the same original moving-observer Q_t has

    E Q_t^dagger Q_t E >= (1-y^(-16 gamma)) E,

and its kernel has the original increasing physical kinetic floor
conditional on the other original angle/history/overlap inputs. These
are not a Hamiltonian mass gap, nor a floor on the kernel of the
fixed-stage observer. The count of its rows is unchanged.

The exceptional event contribution in original MovingObserver/sources.md
has fixed-degree row/list costs at most polynomial times rho^(-M) on each
draw, from its own Paths and Sharp inputs. Even if this bound is enlarged
to F_N rho^(-M), multiplying by the above geometric exceptional
probability and the explicit positive powers of a (e.g. a^(1/512))
still tends to zero and meets each weaker final power of a in that
argument. This is only the stated local probability/exceptional error
mechanism. Existing other physical source comparisons with purely rapid
remainders or losses in inverse powers of y must retain their own
original bounds unless independently revalidated; one cannot multiply
an arbitrary rapid remainder by F_N. In particular no global
replacement of P_N in Probe(1), Running(1), or the entire U07 rubric
is claimed.

## 3. Remaining concrete supplier

A true weaker bound at all stages could follow from the exact
neutral/charged symmetry removing first-order g contributions, a
second-order marked Taylor estimate with at most fixed powers of
log(1+j), and a summable fully generated corrected seed error, all on
the same fitted physical trajectory. The actual first top quadratic
calculation in FIRST-CHARGED-COMPARISON.md is not an all-depth
supplier. A polynomial bound in x_j instead of log x_j is insufficient
without its associated decay powers. The corrected common generated
regular/forced source and its matched charge-two linear operation are
the genuine remaining mathematical work. No score transition follows.

## 4. A sharper split: subpolynomial Taylor prefactors are enough

The actual stage polynomials in Running §1 are not necessarily fixed
powers of log x_j: they include S_j=exp((log log x_j)^2).
Distances (1)–(2) directly give log p_j<=C(1+log log x_j)^2,
so this actual stage polynomial is x_j^{o(1)}. A true per-step marked
amplification 1+x_j^(-1+o(1)), or
1+C_j g_j² with C_j=x_j^{o(1)}, g_j²=x_j^-1, is therefore sufficient
for the following slightly stronger reduction, even without the
polylog bound of §1. Its product has an envelope F_N with
log F_N=N^{o(1)} in the precise sense log F_N=o(N^epsilon)
for every epsilon>0. For each epsilon use the eventually valid
per-step bound C_epsilon j^(-1+epsilon/2) and sum it to obtain
this limit. Such an F_N absorbs fixed polynomial powers and is closed
under the fixed products and sums used below. Then F_N rho^b,
F_N rho^(-M)L^(-cu), and F_N rho^(-M)a^b are still rapid.

It is not generally true that F_N exp(-c S_y²) tends to zero in this
larger class. Fortunately the original Tilt recurrence does not need
this product. Preserve the bare true face birth separately as

    U=P_N exp(-c S_y²), V=P_N, H_j=F_N rho a_j.

Keep the original stage hit and root prices p<=P_N, which are
polynomial in N at fixed plateau. The all-order mass Cauchy estimate
only uses sup H_j times fixed P_N factors becoming small. The
strong-face cost requires P_N U small, not F_N U: the face-only
linear transfer and root count do not use the charged mass-column
product. Marked X with no mass also satisfies the fixed specified-root
linear factor; a positive mass hit enters nonlinearly through H_j.
Consequently

    u_{r+1} <= (q+P_N(u_r+H_j))u_r,
    w_{r+1} <= (q+P_N(u_r+H_j))w_r

close on u_r<=C U L^(-2r), w_r<=C V L^(-2r), with q<=L^-2/4
and P_N(U+sup H_j)<=L^-2/4. Here U,V contain no F_N.
The positive mass-degree bound is
u^+_{r+1}<=(1/2)L^-2 u_r^++P_N u_r H_j; it follows that
u_r^+<=F_N rho a_j after enlarging the envelope a fixed amount.
Next the original w^+ bound gives
w^+_{r+1}<=(1/2)L^-2 w_r^++F_N rho a L^-r.
Summing gives w_r^+<=F_N rho a L^-r. All scalar and terminal divisions
then give the two conclusions of §1, and §§2–3 still apply.
No strong-face weight has been charged an F_N factor without its
suppressing mass radius. The complete marked hit primitive itself
retains the original strong-face reserve and polynomial local prices;
this split does not provide those primitives.

This improves the precise missing charged estimate for this downstream
observer: it would suffice to prove its near-free normalized
amplification 1+O(p_j x_j^-1) under genuine whole selected histories,
rather than the exact logarithmic running coefficient. It is not
enough to assert 1+O(p_j x_j^-1/2) by a first-order norm bound.
The actual first-order cancellation and second-order marked Taylor
and finite wave/reset contributions must be proved on the actual
same source at every stage. No all-depth claim follows yet.
