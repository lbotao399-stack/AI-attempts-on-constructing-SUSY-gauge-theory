# What is now controlled, and the remaining endpoint calculation

## 1. The question retained from #247 and #223

The original physical numerator and denominator are

\[
p=P/Z_N^2=s_2\tau_1-s_1\tau_2,
\qquad \delta=\widehat\delta/Z_N^2=c_1\tau_2-c_2\tau_1.
\]

Each product contains two independent original histories. In #247's
complete thermal variables, \(p=-Gz\) and
\(\delta=W(1-a/G)-c_1z\). The bare-mass term is not an independent positive
anchor. #223 controls certain omitted center tails, but does not give
the sign of the retained numerator. These inputs are preserved.

This work keeps the original Wilson action and positive-mass Pfaffian
probability. It conditions on selected original links; it does not
substitute a restricted field ensemble, a flat gauge history, a different
source, or an independently normalized numerator history.

## 2. New complete-source reduction

For each history, take all links internal to the five-slice source slabs
\([t-2,t+2]\) and \([-2,2]\). Each block has \(19N^3\) links; their endpoint
supports are separated by \(d=N/3-4\). Fix their exterior only during the
conditional calculation, then integrate it with its original marginal.

Exact spatial resummation in the full Wilson inverse gives

\[
\kappa=m^{-1}(1+m)^{-d}.
\]

The two-potential identity keeps a signed leading open line, with the
left and right source factors depending separately on their own block.
The remainder crosses between the supports three times. The change from
the actual conditional density to the reference product is priced by the
full Pfaffian cross-ratio; it has the same three-traversal upper bound.
For arbitrary original block changes \(v_E,v_F\le8\), set

\[
\ell_E=1+v_E/m,\quad \ell_F=1+v_F/m,\qquad
e\le\ell_E\ell_F
       [v_Ev_F+4\pi^2|E||F|]\kappa^3.
\tag{1}
\]

This is an upper envelope for the complete per-source operator error.
It includes the normalized density correction. It has no smallness
assumption on a scattering series.

The full original row norms give the signed, two-history enclosures

\[
\begin{aligned}
|p-p^*|&\le E_P
 =4608\sqrt2\,N^3(2\kappa e+e^2),\\
|\delta-\delta^*|&\le E_D
 =9216\,N^3(2\kappa e+e^2).
\end{aligned}
\tag{2}
\]

Here \(p^*,\delta^*\) are built from the exterior-integrated signed
readout anchors in `source_sewing.md`. Each starred scalar is its real
part after the full original spinor contraction; the original scalar
is real and this projection only decreases its error. Products are
taken **after** each history is integrated. Averaging products at one common exterior would
be a different quantity and is not used.

The complete dressed source row also has a genuine conditional
cancellation: its one-block mean has no charged interior columns. For
the five-slice slab, the averaged dressed factor has zero center-slice
columns, with boundary layers retained. This is proved for the whole
cofactor row, not by multiplying separately centered factors.

## 3. Two distinct precision statements at the actual positive mass

At \(m_+=1/2592\), \(q=(1+m_+)^{-1}=2592/2593\), and
\(\ell_E=\ell_F=20737\), (1) gives the explicit envelope

\[
e_N=20737^2[64+1444\pi^2N^6]
           [2592q^{N/3-4}]^3.
\]

Exact rational inequalities certify

\[
e_N/\kappa<10^{-12}
\qquad(3\mid N,\ N\ge600006).
\tag{3}
\]

Equation (3) is relative to an inverse **upper bound**, not to an
evaluated current or signed numerator.

There is also a stronger asymptotic comparison to an actual physical
readout. The exact pinned PR #207 frequency theorem, already imported
by #247, gives for the full current at this same positive endpoint

\[
c_2(N/3)=\exp[-\mu N/3+o(N)],\qquad
\mu=\log(2593/2592)>0.
\tag{4}
\]

It applies to the original unconditioned interacting law, both spin
projections and complete electric/magnetic source combinations. Combining
(1)–(4), without changing the mass or coupling, proves the new relative
error statement

\[
\boxed{\limsup_{\substack{N\to\infty\\3\mid N}}
\frac1N\log
\frac{|p-p^*|+|\delta-\delta^*|}{c_2(N/3)^2}
\le-\frac23\log(2593/2592)<0.}
\tag{5}
\]

Use \(\log0=-\infty\). The proof bounds the numerator by the explicit
\(E_P+E_D\); its exponential rate is \(-4\mu/3\). Subtracting the
\(-2\mu/3\) denominator rate gives (5). No numerical onset is supplied by
the imported theorem, so **600006 is not a certified onset for (5)**.
This is a dependency on the stated physical-frequency theorem, not a
claim that finite tests prove that theorem.

## 4. Why this still does not supply an endpoint sign

The remaining quantity is explicit: the signed exterior-integrated
anchor \(p^*\). The complete-source error now has a physical current
scale, but its signed center has not been evaluated. To certify a
positive original numerator at a specified admitted mass and cutoff,
one must establish

\[
p^*>E_P.
\tag{6}
\]

For a negative numerator, the necessary corresponding sufficient test
is \(p^*<-E_P\). Regularity requires a same-mass determinant margin, e.g.
\(|\delta^*|>E_D\). If this holds, an explicit quotient bound is

\[
\left|\frac p\delta-\frac{p^*}{\delta^*}\right|
\le\frac{E_P+|p^*/\delta^*|E_D}{|\delta^*|-E_D}.
\tag{7}
\]

No value in (6) or its negative counterpart is claimed in this packet.
The original common forest interval includes negative masses; the new
positive-probability argument does not extend there by changing a
Pfaffian to its absolute value. Opposite endpoint signs alone would also
leave the original regularity requirement at the selected root to check.

The next mathematical calculation is therefore (6), together with the
determinant margin, for the boundary-supported signed anchors under the
**actual exterior marginal**. Their full integral is the object to bound;
neither conditional reference factors nor gauge-invariant shape variables
are to be declared independent after the exterior is restored.

## 5. Independent routes and retained failure evidence

| Route checked | Exact result | What remains |
|---|---|---|
| Positive conditional block integration | Full-source factorization plus (1)–(5), and exact dressed-row interior cancellation | The signed boundary/exterior anchor |
| Gauge-orbit centering | Color averaging projects onto the invariant trace with eigenvalue one; the actual source/payload conditional Hilbert correlation is one almost everywhere for a nonzero source site | The invariant shape integral cannot be deleted |
| Direct transfer positivity and frequency | Positive norms and the imported physical decay rate remain valid | They do not determine the mixed electric/magnetic overlap entering \(p^*\) |
| Applying vacuum decay directly to an inserted line | A full Wilson shortest-path coefficient has only one traversal; the exact sewing remainder has three only after its leading term is retained | The leading open line must remain in the signed anchor |

The rank and path fixtures are exact algebra checks with their stated
scope. They are not physical endpoint counterexamples. The already
excluded pointwise clover-power majorant was neither retried nor counted
as a new result. No finite gauge toy is promoted to the original measure.

## 6. Handoff and acceptance

Preserve #149/#150 and their owner. This packet requests no score,
criterion, task-assignment or route change. The exact CPU commands,
saved outputs and source hashes are in `VALIDATION.md` and `sources.json`.
The separate review labels analytic arguments, finite identities,
inherited hypotheses and the outstanding sign estimate separately.

The draft PR targets main. It is a bounded research supplier result;
no B08 endpoint leaf is presented as closed. It is left to the existing
main process for integration, with no direct push to main and no claim
of maintainer merge approval.
