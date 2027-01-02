# Exact fixed-q leakage and actual selected zero-read same-tag row

This closes the quantitative Fourier leakage estimate needed by the
actual themed residual row, instead of appealing to differentiability
of a chosen occupied frame or a uniform derivative of the trace.

Original native Tap.Tub:
tweight_m(x)=(1+Laurent.size(x))^m,
Cp_m(f,k) means sum_x tweight_m(x)|f(x)|<=k,
RailP_m is this budget in each finite matrix entry.
The actual Laurent.mode(p,x)=exp(i p.x), and tw_n gives
tweight_m(x+y)<=tweight_m(x)tweight_m(y). For the physical four
sign-grid points in each coordinate, the average over all 16 signs
is exactly

    2^-4 sum_{eps in {±1}^4} exp(i q eps.x)
         = prod_{i=1}^4 cos(q x_i).

For any real q and integer x, telescoping the product and using
|cos|<=1 gives

    |prod_i cos(q x_i)-1|
       <= sum_i |cos(q x_i)-1|
       <= (q²/2) sum_i x_i² <= (q²/2) Laurent.size(x)².

The last comparison is the literal L1 size of the original
Cover. Hence for m>=2 and an absolutely summable weighted sequence
c_x with budget k, the *exact average* of its Fourier symbol
satisfies |avg_q c_hat - c_hat(0)|<=q² k/2. No assumption on
each individual q sample, no interchange of conditionally convergent
series, and no frame derivative appears.

Apply this directly to the ACTUAL massRead integrand. Let T_b(p)
be the fixed projected template with raw J constant (the actual
pairTemplate), W_b(p) the actual full cooked same-tag read of
the selected bank, and let their Laurent coefficients be t_b,w_b.
The previous projectedSame_rail bound on the literal onsite δ0 J
and the original Paw gives RailP_m(t_b)<=C_T; the exact selected
sameSilver and projectedSame_rail give RailP_m(w_b)<=C_W k.
These constants are selected before G, N, actual input bank and
trial beta; they depend only on the fixed j,m and finite spin/color
basis. The trace

    tr(T_b(p)^dag W_b(p))=
        sum_{a,b} overline(T_b(p)_{ab}) W_b(p)_{ab}

has Laurent coefficient c_x=sum_{a,b} (revConj(t_b,ab)*w_b,ab)(x).
The exact Tap.Tub.tw_n and the absolute product convolution
give Cp_m(c,144 C_T C_W k), using the actual dimension12.
There is no change to the fixed J or the actual spin/color
pairing; no determinant or physical gap is used. Taking Re is
norm-nonincreasing. Both tags contribute with the actual relative
minus sign and divide by12, so the true measured finite q read
differs from its analytic zero-value reading by at most

    12 C_T C_W q² k

(a harmless explicit common bound; identical constants for both
tags can be chosen by max). The analytic zero reading itself is
bounded by 24 C_T C_W k, and its physical template values are
exactly one as before (rank six on each tag).

Now on the actual full signed, translation and gauge-covariant
selected bank, apply the earlier exact proper/improper spin/color
constant classification: its projected zeroth symbol is ONE
real h0 times the physical paired template, with relative signs
+ for particle and − for hole. If the actual selected measured
canonicalMassRead(q)=0, the preceding estimate gives

    |h0| <= 12 C_T C_W q² k.

Define the exact selected Laurent split in each tag

    A = actual projectedSame(I) - s_b h0 projectedSame(δ0 J),
    R = s_b h0 projectedSame(δ0 J),       s_true=+1,s_false=-1.

The constant is zero for A by the actual classification.
The earlier direct zero-jet argument (A=L A R and inversion
congruence, equal endpoint chirality) gives every first
derivative zero; original weighted m>=2 permits exact derivatives
of its absolute Laurent series. Therefore original valueK / the
actual moments_from_actual_read supplies ChargedMoments_m(A,C0 k),
and RailP_m(R,C0 q² k) by positive prices and finite triangle.
Choose common C0 sufficiently large depending only on C_T,C_W,j,m
(the trivial q<=1 bound is sufficient for the A price).
This is the actual bank after measured-q subtraction and NO
change to the physical AP grid. The analytic p=0 is only a
Fourier symbol, not a permitted lattice mode.

## Actual residual direct root price

The new actualDirectThemedResidual has the same original
selectedSameSilver receiver, finiteSame, directSame_is_finite,
actual Suite/incline, even root tally and tail as the full
relevant actualDirectThemed. Its additional premise is exactly
the preceding actual projected A,R split. Apply original
sameThinSplit with k'=C0 k, r=C0 q² k. It gives direct row cost

    C C0 k/L + C C0 q² k L

plus the genuine sameWindy tail. With original Frequency.small
q<=exp(-L), use L exp(-L)<=1 (exp L>=1+L) to get
q² L <=1/L. Thus the actual full direct row is the original
half-ordered output coefficient times [tail+2 C C0 k/L].
This is the quantitative no-growth bound on the measured residual,
not an arbitrary relevant source. ActualSameTagResidualRome wires
this theorem to the same actual original OPxSame/selected meters,
arch and flag owners; slip=false is exactly zero via EvenLaurel.tone.
Its exact selected split premise is the physical classification
above and must be registered with the actual canonical residual
and original source receiver; no new fit or momentum grid is allowed.

The tetra-color/signed classification and zero-jet source remain
candidate Lean proofs, as do the new direct receivers. This is a
source-level quantitative proof with explicit uniform constants in
the physical row, not native compilation. In the whole RG step the
forced owner, nonlinear real/complex source prices and mass shooting
still remain genuine work. No target grade.
