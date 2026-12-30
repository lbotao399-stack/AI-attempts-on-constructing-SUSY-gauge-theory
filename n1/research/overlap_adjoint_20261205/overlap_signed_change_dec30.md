# Changing the spin signs of the occupied determinant

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Li Botao, operator. OpenAI Codex GPT-6 /root, 30 December 2026 UTC.
Adjoint overlap C16–C17, Xu U03–U04 and U16.
[Input 49cdb6d62](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/49cdb6d6257a9a17110e5b8d2d4a21ad40a9c213).
[Lean verification](SignedChange/README.md).

Use the native smooth row with matching odd widths $M,LM$ and
odd block side $L$ of [Free angle](overlap_free_angle_dec30.md).
Write $m$ for the coarse period, $n=mL$ for the fine period and
$a=b/L^3$ for the rate of [Signed cell](overlap_signed_cell_dec30.md).
Use [Pressure (1)–(4)](overlap_signed_pressure_dec30.md) with its
same $b,\varepsilon>0$, $\delta L^{56}\le\varepsilon$, adjoint
plaquette defects, coarse to straight differences, wave deviation
and incoming graph norm at most $\delta$. Both configurations must
satisfy these bounds. The wave is common.

Change any of the four spin signs, keeping the gauge fields fixed.
For the positive square root of the completed Gram determinant,
at zero incoming graph the result is
$$
 \left|\log\sqrt{\det Z}-\log\sqrt{\det Z'}\right|
 \le 3(L^4+1)m^4\,\mathrm{logChange}(L,b,B,0)\,e^{-amL}.
 \tag{1}
$$
Here and below a prime compares two inputs to the **same** Gram,
$B$ is the free inverse constant and §3 gives the factor in (1).
For unit complex characters (1) concerns the modulus. For quaternionic
data use the paired orientation of [Rectangular (4)](overlap_occupied_determinant_dec24.md).
Sections 4–5 give the normalized estimate uniform in the number of
regular steps.

## 1. Which paths detect a change

Use the fine distance $d$ of Signed cell §1. For a nonnegative
$a$-Lipschitz function $f$ on the fine sites, use the two absolute
row and column bounds of Signed cell §1 also with weight
$e^{f(x)+f(y)}$. Here $x,y$ are the positions of the matrix slots.
A coarse slot at $x$ has fine position $Lx$. The inequalities
$$
 e^{f(x)}\le e^{ad(x,y)}e^{f(y)},\qquad
 e^{f(y)}\le e^{f(x)}e^{ad(x,y)}
$$
allow multiplication on either side by a matrix with the ordinary
weight $e^{ad}$. In $XY-X'Y'=X(Y-Y')+(X-X')Y'$ apply the two
endpoint factors to the difference only.
[Log](SignedChange/SignedChangeLog.lean) proves these bounds and
the integral identity used below.

Multiply each directed link from $x$ to $y$ in the first configuration
by $u(x)\overline{u(y)}$, with $|u(x)|=1$, including the spin phase
before this multiplication. Assume the resulting links agree with
the second whenever $f(x)+f(y)>a$. On the coarse lattice use $f(Lx)$,
$u(Lx)$ and $aL$. If a fine path of length $\ell$ has different
transports, some step $v\to w$ differs. For the lengths $\ell_1,\ell_2$
before and after that step,
$$
 f(x)+f(y)\le a\ell_1+f(v)+f(w)+a\ell_2\le a\ell .
 \tag{2}
$$
Each of the 24 shortest coordinate orders has length $|r|_1$ for
cover displacement $r$. The [path and sign proof](SignedChange/SignedChangeSign.lean)
takes the difference before grouping displacements by torus endpoint.

To compare spin characters $\chi,\chi'$ at the diagonal over $c$,
take $f(x)=a\max(0,n/2-d(c,x))$. Choose any shortest integer lift
$r_x$ from $c$ to $x$. For the winding phase of Signed cell §1 use
$$
 u(x)=\mathrm{phase}(\chi,c,r_x)
       \overline{\mathrm{phase}(\chi',c,r_x)}.
$$
If a displacement $r$ from $x$ to $y$ satisfies
$a|r|_1<f(x)+f(y)$, both heights are positive by the Lipschitz bound,
and
$$
 |r_x|_1+|r|_1+|r_y|_1<n,\qquad
 r_x+r-r_y\in n\mathbb Z^4,\qquad r_x+r=r_y .
$$
The two multiplicative winding identities give
$u(x)\mathrm{phase}(\chi,x,r)\overline{u(y)}=\mathrm{phase}(\chi',x,r)$.
The coarse steps have fine length $L$ and the same winding at both
resolutions. This proves the agreement assumption on both lattices,
including ties and all periodizations.
[Deck](SignedChange/SignedChangeDeck.lean) and
[Frame](SignedChange/SignedChangeFrame.lean) also give conjugation
of the sign and invariance of the diagonal logarithm. The magnetic
links are unchanged.

## 2. Projection and transfer bounds

The ordinary bound on the raw sign matrix is
$A=12\,\mathrm{nativeMoment}(0)$. By (2), the difference costs at
most $2A$ with both endpoint factors. For two square defects $E,E'$
of ordinary cost at most $1/2$, a difference of cost $C$ gives
$$
 \operatorname{cost}(E^j-E'^j)\le 2Cj\,2^{-j},\qquad
 \sum_{\substack{j\ge0\\\mathrm{sign\ series}}}2Cj\,2^{-j}=4C.
$$
Here cost denotes the larger weighted row and column bound.
The binomial coefficients have modulus at most one. The defect
difference costs at most $2A(2A)$ and the inverse square root
costs at most two. Thus the [paired projection](SignedChange/SignedChangePair.lean)
has ordinary and difference bounds
$$
 \mathrm{projectionSize}=(1+2A)/2,\qquad
 \mathrm{projectionChange}=(1+4A^2)\,2A .
$$
The complement on the coarse summand changes the difference sign
only. A smooth row entry which changes has $f(x)+f(y)\le12\,\mathrm{nativeRate}$
by (2) and the exact displacement support in Signed cell §4.
With the common wave of modulus at most two the two row bounds are
$$
 \mathrm{waveSize}=2\,\mathrm{endCost}\,L^2,\qquad
 \mathrm{waveChange}=4e^{12\,\mathrm{nativeRate}}\mathrm{endCost}\,L^2 .
$$
Use $G$ for the bound with both endpoint factors on the difference
of the two incoming graphs after conjugation. At zero graph $G=0$.
In the chiral transfer $R$, the lower left block before masking
is $S(1+C_{\rm gr})$. Its difference costs at most
$\mathrm{waveSize}\,G+2\,\mathrm{waveChange}$.
The full bounds are therefore
$$
 D=2+2\,\mathrm{waveSize},\qquad
 E=G+\mathrm{waveSize}\,G+2\,\mathrm{waveChange}.
$$
Here $D,E$ now bound $R$ and its difference. For $W=R\mathcal P$,
$Z=WW^\dagger+1-U$ with the common chiral mask $U$,
[Gram](SignedChange/SignedChangeGram.lean) gives
$$
 \mathrm{gramChange}
 =2D\,\mathrm{projectionSize}
    (D\,\mathrm{projectionChange}+E\,\mathrm{projectionSize}).
$$
For $W^\dagger W+1-\mathcal P$ add $\mathrm{projectionChange}$.

## 3. The logarithm

For the two positive matrices $X,Y$ after the frame change use
$X_t=1+t(X-1)$ and $Y_t=1+t(Y-1)$. Multiplication on the left by
$X_t$ and on the right by $Y_t$ proves
$$
 (X-1)X_t^{-1}-(Y-1)Y_t^{-1}=X_t^{-1}(X-Y)Y_t^{-1}.
$$
Indeed $(X-1)Y_t-X_t(Y-1)=X-Y$ without commuting $X$ and $Y$.
The interpolated inverse cost from Pressure §1 is $2C'L^{14}$,
with $C'=\mathrm{inversePrice}(b,24,2(B^2+1))$.
Integrate from zero to one and divide the diagonal by its two
endpoint factors. With
$$
 \mathrm{logChange}(L,b,B,G)=(2C'L^{14})^2\,\mathrm{gramChange},
$$
the diagonal bound at $c$ is $\mathrm{logChange}(L,b,B,G)e^{-2f(c)}$.
The original diagonal is invariant under the frame change. Center
the comparison separately at each retained entry. Discarded rows
vanish exactly. The half trace over $6(L^4+1)m^4$ entries proves
(1), and also gives the version with $G$ when its bound holds for
every center. The [spin proof](SignedChange/SignedChangeSpin.lean)
requires no interpolation between the gauge fields.

For fixed character and zero graph take $u=1$ and
$f(x)=a\max(0,r-d(c,x))$ for any $r\ge0$. Assume the two actual
directed adjoint link assignments agree at every starting site
strictly inside the ball on each lattice, measuring the coarse
sites at their fine anchors. If $f(x)=0$, then $f(y)\le a$ at a
fine neighbor and $f(y)\le aL$ at a coarse neighbor. Thus (2)
applies and the diagonal difference is bounded by
$\mathrm{logChange}(L,b,B,0)e^{-2ar}$.

## 4. All regular scales

For $L>1$ take coarse periods $mL^j$. Write $d_m$ for the sum of
the right hand side of (1) over these periods. With $r=aL/2>0$,
$$
 \frac{(rx)^4}{24}\le e^{rx},\qquad
 x^4 e^{-2rx}\le\frac{24}{r^4}e^{-rx},\qquad L^j\ge j+1 .
$$
Consequently [Scale](SignedChange/SignedChangeScale.lean) gives
$$
 \begin{aligned}
 d_m
 &=3(L^4+1)\,\mathrm{logChange}(L,b,B,0)
   \sum_{\substack{j\ge0\\\mathrm{scales}}}
    (mL^j)^4 e^{-amL^{j+1}}\\
 &\le 3(L^4+1)\,\mathrm{logChange}(L,b,B,0)
          \frac{24}{r^4}\frac{e^{-rm}}{1-e^{-r}}
 \ \longrightarrow\ 0 .
 \end{aligned}                                                   \tag{3}
$$
This limit fixes $L$ and is uniform in the finite depth and the
choice of each entering odd width.

For depth $N$, take one actual $SU(2)$ link field on each period
$mL^j$, $0\le j\le N$. At each $j<N$ use that field as the coarse
argument and the next field as the fine argument. Impose all the
loop and straight bounds simultaneously. For $\delta>0$ this is
a closed subset of the compact product containing a neighborhood
of the trivial history. Each test is continuous and has value zero
at the identity. The finite product of the original normalized link
Haar measures therefore gives the set positive mass.
See [Regular](SignedChange/SignedChangeRegular.lean).

On this set take the product of the $N$ occupied roots, each with
zero incoming graph. Every finite path is continuous. The cover
series is uniformly dominated by the summable norms of the Fourier
coefficients. The sign series is uniformly dominated by $2^{-j}$
at order $j$. Finite matrix operations, determinant and positive
square root give [continuity](SignedChange/SignedChangeContinuity.lean)
of the product. It is bounded and strictly positive on the compact set.
For any measure there, multiplication by a common nonnegative integrable
density of positive integral gives two integrable weights $X,Y$ of
strictly positive integrals $P,Q$. In particular the restricted product
Haar law with common density one satisfies all these requirements.

## 5. Keeping both denominators

Let $K=\exp d_m$. Equation (3) and positivity give $X\le KY$,
$Y\le KX$ even at common zeros. Thus $P\le KQ$ and $Q\le KP$.
The [pointwise comparison](SignedChange/SignedChangeLaw.lean) is
$$
 (K^2-1)|XQ-YP|
 \le (K^2+1)(XQ+YP)-2K(XP+YQ).
$$
When $XQ\ge YP$ the slack is $2(KP-Q)(KY-X)$.
When $XQ\le YP$ it is $2(KQ-P)(KX-Y)$.
The integral of the right hand side is
$2(K-1)^2PQ-2K(P-Q)^2$. At $K=1$ the weights coincide.
For $K>1$ divide by $(K^2-1)PQ$. For any common measurable complex
test $F$ of finite essential supremum $\|F\|_\infty$,
$$
 \left|\int F\left(\frac X P-\frac Y Q\right)\right|
 \le \|F\|_\infty\int\left|\frac X P-\frac Y Q\right|
 \le 2\|F\|_\infty\,\frac{e^{d_m}-1}{e^{d_m}+1}
 \ \longrightarrow\ 0 .                                       \tag{4}
$$
The integrals use the same measure as $P,Q$.
[History](SignedChange/SignedChangeHistory.lean) proves the two
normalized laws with a common threshold. Equation (4) applies to the
smooth occupied products just specified. Extending it to the physical
ratio requires the propagated graph, the remaining spin-dependent
weights, source insertions and rough histories. No change of magnetic
gauge sector or mass-gap conclusion follows from (4).
