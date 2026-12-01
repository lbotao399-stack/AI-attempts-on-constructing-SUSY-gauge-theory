# Actual AP replica locks on a finite sparse family of spatial slices

Use the native conditional half-amplitude and the same true Z of
x3_true_ap_one_slice_replica_lock.md at the original near-pole bare
mass. Take a fixed finite collection of distinct interior time slots
in one half and their reflected partners. At slot j lock \(s_j\)
spatial links \(S_j\), with the number of slots and all \(s_j\)
fixed. Each block is separated by at least a fixed positive
physical time from all other blocks and both cuts. There are no
frozen temporal links crossing any of the unmarked intervals.
Allow one or more exact coherent one-slice marks, with all
literal coincident products combined as single marks and their
bounded relative fiber derivatives. Degree, supports and number
of separately marked blocks are fixed. Treat either source parity,
and preserve the actual Wilson–Majorana AP thermal trace,
\(3\mid N\), \(N\ge36\), \([-1/2592,0]\) and
\(\beta=4\log N/K\) with fixed \(K>0\). No pointwise absolute
Pfaffian replaces the signed vacuum normalization.

## 1. Exact physical factorization, and its hypothesis

Let \(g=\{g_j=U_{S_j}(t_j)\}\) collect the locked link variables.
At fixed cutoff the conditioned native half-amplitude \(\Phi(g)\)
has values in the Hilbert–Schmidt maps between the unmodified
physical cut spaces, divided by \(\sqrt Z\); include a finite
number of open rows as in the one-slice theorem if desired.
Use the product normalized Peter–Weyl basis on these independent
Haar integration coordinates. The Fourier half-amplitude is
the exact product with a marked kinetic-centered block
\[
 J_j(\ell_j)=K^{1/2}\big[\,\overline{e_{\ell_j}}\,A_j\,\big]K^{1/2}
\]
at each slot and powers of the original physical \(X_{\rm p}\)
in every empty interval. \(A_j=vF_m[O_j]\) is its complete
canonical coherent map; for a scalar lock with no source it is
\(vF_m\). The outer cut projections, and the physical projections
between blocks, are retained.

Why the interior neutral restriction is exact here: in the
original-time-link formulation the unmarked temporal link
integral inserts the gauge average \(\mathcal P=\int dg\,U(g)\)
between adjacent time slices, with the same positive K commuting
with it. A coefficient depending only on actual spatial links
and coherent pins at one slice does not modify that temporal
link integral. Fourier factorization gives a product of precisely
such coefficients on each slice. Gauge-noninvariant Fourier
basis rows are allowed; the integrated \(\mathcal P J_j\mathcal P\)
is taken for the **whole** Fourier mark and pins at that slot,
not for any open color or Grassmann factor alone. One may perform
the exact canonical transfer without globally choosing temporal
gauge to see these independent unmarked projections. Inserting
projectors after parts of a mark that cross time is not justified
by this argument.

One may also leave an intervening bounded-width marked slab
*unconditioned*, including all electric leaves and their
temporal links. Use its exact native block and restrict only
the unmarked intervals outside its entire gauge/Berezin support.
In particular the full original two-oriented clover–gluino
can be retained as such a separate block; its conditional
coefficients at its own electric edges are not part of the theorem.

## 2. Normalized Schatten factors with the actual time ledger

Split each positive empty interval between consecutive slots
into a left and right portion, with lengths at least
\(\epsilon N\) for some fixed \(\epsilon>0\) after decreasing
the allowed compact time separation. True positive fractional
powers may split an existing unmarked transfer factor; they
do not create a new marked time. For each one-step marked slot,
call the two assigned empty lengths \(r_j,q_j\). The total
assigned time is \(N/2\), including all mark widths (and any
identity factors); using odd temporal periods merely changes
the unmarked far half power. In a given differentiated Fourier
term the ordinary kinetic half-powers on either side of the
mark cost a half-step each, exactly as in the audited one-slice
proof. In particular define
\[
 t_j=r_j+q_j+1,\quad p_j=N/t_j,\quad
 p_{L,j}=N/(r_j+1/2),\quad p_{R,j}=N/(q_j+1/2).
\]
Then \(1/p_j=1/p_{L,j}+1/p_{R,j}\).
For two Casimirs per locked edge, Haar integration by parts
at each slot produces the same derivative factors as in the
one-slice proof. Let
\(M_j=\omega(\prod_{e\in S_j}(1+C_e)^{\lceil2/\epsilon\rceil+1})\),
the actual signed physical neutral Casimir moment, and
\(a_j,b_j\) the exact cut comparison constants on \(S_j\).
The same two endpoint Schatten estimates, with projection
only on the physical outer legs, give
\[
 \frac{\|X_{\rm p}^{r_j}\mathcal P J_j(\ell_j)
                  \mathcal P X_{\rm p}^{q_j}\|_{p_j}}{Z^{t_j/N}}
 \le C_j(1+\beta)^{4s_j}(b_j/a_j)
           M_j^{(r_j+q_j)/N}
        \prod_{e\in S_j}\frac{\sqrt{\ell_e+1}}{(1+c_{\ell_e})^2}.
 \tag{1}
\]
This inequality is exact on the actual transfer with the
finite mark conventions. If two slots share the same spatial
link at different times, their Fourier variables are distinct;
the same physical moment bound can be applied to each slot
without assuming any independence in the gauge probability.
There is no use of a larger charged trace for the derivative
factor: the D word belongs to the unprojected middle factor,
and its quadratic form comparison is taken before restricting
the **whole** slot to physical legs, as in the proven one-slice
bound. The Casimirs themselves preserve Gauss.

For the unconditioned full electric or magnetic block, the
Direct Ward companion dressed_thermal_mark_bound.md factors its
width-two block through the original kinetic-centered \(X\).
A bounded relative kernel is \(X^{1/2}UX^{1/2}\) within its
middle slot, whereas the derivative terms have genuinely
gauge-invariant \(B_e X\) or \(X B_e\) with \(B_e^\dagger B_e\)
bounded by the physical Casimir. With the outer half powers
appropriate to the actual two-step block, use the same ALT
estimate in its allotted macroscopic empty interval and put
\(t_j=r_j+q_j+2\) for that block. The original full source
width, both electric orientations and their complete
canonical-force remainder remain; no derivative of a locked
neighbor is suppressed. This attaches a fixed polynomial
factor to the right of (1), with no Peter–Weyl weights for
an unconditioned block. If its marked supports overlap another
block the theorem does not apply unless their composite
contact-complete block already has the required norm bound.

Apply product Schatten Hölder to all the actual factors:
\(\sum_j1/p_j=1/2\), and \(\prod_j Z^{t_j/N}=\sqrt Z\)
exactly. Each fixed Fourier half-vector thus satisfies a
polynomial actual norm bound times the tensor product of
the displayed angular weights. Parseval now pays the full
sparse replica lock
\[
       \int\|\Phi(g)\|_{\rm HS}^2\,dg \ \le\ N^{O(1)}.
 \tag{2}
\]
If using finitely many open source labels, sum the corresponding
bound. The exact angular sum for every lock coordinate is the
same convergent \(\sum_{\ell\ge0}(\ell+1)^3/(1+c_\ell)^4\).
Everything uses the original same-mass signed vacuum Z.
The same inequality gives an op-TV bound on the paired
conditional cofactor kernel after its true complementary
integrations. The two-side reflected Gram and its mixed-parity
zeros are not changed.

The Fourier tail at any one coordinate \(\ell>L\) in (2)
is at most the same polynomial in N times \(O((L+1)^{-4})\),
since each coordinate summand is \(O((\ell+1)^{-5})\).
Thus with a sufficiently large polynomial angular cutoff,
a concrete fixed finite source test on such a sparse
family can be reconstructed to prescribed polynomial AP
precision, even after its genuine polynomial source
renormalizations. This is an error estimate, not a
lower bound on its low angular coefficients.

## 3. Whether this applies to the actual high travel

It applies directly to finite separated magnetic/spatial-source
words, to their spacetime smearing on compact supports with
uniform separation and collars, and to a full original clover
at an additional unconditioned marked slab as above. It also
applies to a polynomially small residual if that residual
really is a finite fixed collection of spatial coherent
words at such sparse slots, or a sum with physical tensor
coefficient norm small enough to pay the fixed powers of N.
This is now a quantitative and testable factorization criterion.

The supported EOM high-travel row \(H^k v\) of the soft packet
does **not** meet the criterion in general. In temporal gauge
its coefficients are expressed using spatial \(X(U_t)\) on
successive times, but undoing that gauge makes the open
adjoint transport visible across their cuts. Those separate
slots do not become independent gauge-invariant multipliers.
Already a single covariant temporal transport can carry an
adjoint endpoint across the purported checkpoint; averaging
that endpoint by itself gives zero, whereas the paired
transport is nonzero. The elementary exact compact identity
\(\int\mathrm{Ad}(U)_{ab}\,\mathrm{Ad}(U)_{cd}\,dU
=\delta_{ac}\delta_{bd}/3\), contrasted with
\(\int\mathrm{Ad}(U)_{ab}\,dU=0\), displays precisely
the channel that would be thrown away. This is not a proof
of smallness or largeness in the actual Wilson law.
On backtracking paths even two adjoint legs need not be
in the singlet component; the complete channel is retained
until done. Moreover the actual k-step probe visits dense
fine slices: treating them as sparse locks would destroy
the fixed lower bound on the thermal fractions and fixed
Casimir order. The angular and time ledgers must both be
satisfied.

### Concrete remaining lower experiment

Use one genuine complete full clover block at the physical
near-pole mass and a sparse test trial built from the proven
marked factors, without attempting to neutral-project
open temporal gauge paths. The now-controlled finite
Peter–Weyl expansion supplies upper norm/tail control for
each whole trial at the exact AP denominator. To prove
a continuum odd norm is nonzero, the missing calculation
is a **signed mixed overlap** of that true clover with a
trial normalized in physical continuum units, uniformly
away from zero at separated times. AP Cauchy then gives
the lower, but no such mixed value has been proved here.
An upper lock bound, a nonzero finite-cutoff diagonal, or
an unsourced low-energy eigenstate does not meet this
condition. No X3 closure or score change.
