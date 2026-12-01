# Actual one-loop-pole-approaching sequence with contact but no odd propagation

This is a rigorous failure of inferring a near-critical odd-source
floor from the audited magnetic coherent contact and even the
correct one-loop bare mass coefficient. It uses the **original**
Wilson–Majorana AP trace and the same-source heat response, not a
free or artificial spectral model. It does not address a trajectory
whose renormalized mass is independently controlled to all
necessary orders, and it gives no score change.

Use compatible physical cubic periods as in
x3_b08_full_tube_odd_source_vanishing.md (e.g. \(N=3\cdot 2^j\)),
\(a={\cal L}/N\), fixed \(K>0\), \(\beta=4\log N/K\), and the
original real spatial seam and AP time closure. Let \(b_{\rm pole}\)
be the pinned additive Wilson one-loop coefficient in stiffness
units. We construct, by diagonal choice, one cofinal admissible
mass history with
\[
             -\beta m_N\ \longrightarrow\ b_{\rm pole},
\]
but superpolynomially vanishing separated local odd correlations
and absence of any polynomially normalized low marked weight.

## 1. Exact native contact and heat response for the same source

Use the fixed nonzero coherent magnetic row \(f_B\) of
x3_near_pole_native_magnetic_contact_floor.md. It includes its
complete spatial clover, not a single plaquette. Let
\(a_B=F_m^{-1/2}c(f_B)F_m^{1/2}\) as a native slice operator.
In the original spatial multiplication transfer frame put
\(O=a_B+a_B^\dagger\), a genuinely Hermitian odd local source
with no changes to the signed transfer or extra flavor.
The pure-annihilator property gives \(a_B^2=0\), so
\[
 \mathcal G_N(0)=Z_N^{-1}\mathrm{Tr}_{\rm phys}(T^N O^2)
 =\omega_m(\{a_B,a_B^\dagger\})
 =\omega_m(f_B^\dagger b^{-1}f_B)\ \ge c/\beta.
 \tag{1}
\]
The contact bound is uniform for the eventual chosen \(m_N\to0\).
Here \(u=0\) means the actual OS canonical norm/contact
quantity; we do **not** equate it to the literal coincident
Grassmann product. For \(0<u<N\) with disjoint local supports,
\[
 \mathcal G_N(u)=Z_N^{-1}\mathrm{Tr}_{\rm phys}(T^{N-u}O T^u O)
\]
is the exact original separated current of the corresponding
linear magnetic row and its canonical reflected superposition,
with the original coherent normalizations at each slot. It
is nonnegative by physical transfer. The bounded row norm and
local canonical map make (1) well-defined and give a fixed upper
bound, independent of total Fock dimension.

With \(\lambda_i>0\) the original projected transfer eigenvalues,
\[
 d\mu_N(E)=Z_N^{-1}\sum_{i,j}\lambda_i^N |O_{ij}|^2\,
                \delta(E-\log(\lambda_i/\lambda_j))
\]
is the actual same-source contact spectral measure, supported
between opposite parity states, without removing either long
or short thermal arc. Its total mass is \(\mathcal G_N(0)\);
\(\mathcal G_N(u)=\int e^{-uE}d\mu_N(E)\). Hermiticity gives
\(d\mu_N(-E)=e^{-NE}d\mu_N(E)\) for \(E>0\). These E are
thermal transfer energy differences, not background Dirac
singular values. In particular for \(\eta\ge0\) and an admitted
positive fine time u,
\[
      \mu_N([-\,\eta/\beta,\eta/\beta])
       \le e^{u\eta/\beta}\mathcal G_N(u).                    \tag{2}
\]
This inequality applies on the actual Hilbert space and keeps
all equal-gap mass. It does not invert an indefinite two-point
kernel or divide by an auxiliary vacuum.

## 2. What the known physical subpole theorem adds at fine heat times

For any fixed \(0<b<b_{\rm pole}\) and \(m=-b/\beta\), use the
complete original inverse bound on the good event and the
undivided exceptional \(F_1\) estimate. All local gluino row
components in \(O\) have the original coherent label and
finite spatial magnetic coefficient. At each vacant time cut
they are genuine linear sources. The finite-range conjugation
proof in x3_b08_full_tube_odd_source_vanishing.md therefore gives
with constants dependent on b, for disjoint slots and
\(u\le N/2\),
\[
   0\le \mathcal G_N(u)\le C_b\beta^{p}
         \big(e^{-\gamma_b u/\beta}+e^{-c_b\beta^2}\big).
 \tag{3}
\]
The magnetic two-point here uses the unrescaled fixed local
coefficients, so no inverse power of a is needed in (3);
allowing finitely many engineering-prefactors would only
multiply the right side by a fixed polynomial in N. The row
support offsets are harmless fixed lengths. The positive
good-event contraction is the actual Wilson inverse, and
the bad term is the same-mass undivided source comass divided
by the original signed Z. No absolute gauge-probability
transfer for a new ensemble is substituted.

Let \(u_N=2\lfloor\beta^3/2\rfloor\). Both \(u_N/2\) and \(u_N\)
fit well inside the disjoint thermal arcs eventually, with
\(\beta^3\ll N\) while \(\beta^3/\beta\sim\beta^2\).
Choose a positive \(\eta_b<\min(\gamma_b,c_b)/8\). Equations
(2)–(3) imply, for each fixed b,
\[
 \mu_N([-\eta_b/\beta,\eta_b/\beta])
       +\mathcal G_N(u_N/2)+\mathcal G_N(u_N)
       \le C'_b\beta^{p} e^{-c'_b \beta^2}.
 \tag{4}
\]
In particular the *actual* heat-shift defect of this same
source, with transfer half-time multipliers \(e^{-u_NE/2}\),
is
\[
 \int |1-e^{-u_NE/2}|^2d\mu_N(E)
  =\mathcal G_N(0)-2\mathcal G_N(u_N/2)+\mathcal G_N(u_N).
 \tag{5}
\]
It is asymptotic to its entire contact scale, not small
relative to (1). All its components are original time
translations or the exact contact, with no hard singular
projector applied to a native operator. The heat times in
(4) shrink to zero in physical time units; the conclusion
is stronger than vanishing at a fixed macroscopic separation.

## 3. Diagonal mass approach to the actual perturbative coefficient

Choose fixed \(b_j<b_{\rm pole}\) increasing to \(b_{\rm pole}\)
and corresponding constants from (3)–(4).
Choose increasing compatible cutoff thresholds \(N_j\) so
that for every compatible \(N\ge N_j\) at the fixed mass
\(-b_j/\beta_N\), the right side of (4) is at most \(N^{-j}\).
Also require \(\eta_{b_j}\beta_N^{1/j}\ge j\) there, which is
possible since each \(\eta_{b_j}>0\) is fixed before \(N_j\)
is chosen. One may simultaneously impose the known
superpolynomial estimates for any countable sequence of
fixed local odd test words, and for times at distance at
least \(N/j\) from each other and collision boundaries.
The fixed-b source proof is uniform over the compact
separated positions, and both exponential terms beat every
polynomial, so finitely many such tests can be paid at
each successive threshold. No rate in \(j\) for the donor
constants is claimed or required.

Define \(m_N=-b_j/\beta_N\) for \(N_j\le N<N_{j+1}\) on this
same compatible family. Then \(m_N\) has the correct
one-loop coefficient, (1) remains positive, and (4)–(5)
give a genuine loss of low-energy weight at that mass.
For every fixed \(\delta>0\) the band
\(|E|\le O(\beta^{-1-\delta})\) lies within the chosen
\(\eta_{b_j}/\beta_N\) eventually; \(1/j<\delta\) and the
threshold inequality give this inclusion. In particular
every fixed physical energy-difference window \(|E|\le L/N\)
has superpolynomially vanishing weight despite (1).
Using \(d\mu(-E)=e^{-NE}d\mu(E)\), the contact-normalized
weight on the large negative-energy wing is at most
\(e^{-N\eta_{b_j}/\beta_N}\), so the normalized contact
actually puts asymptotically all its mass on the
positive, large-physical-energy wing.

For any truthful native Krylov filter built from exact
separated shifts of this same source, its low-band
overlap with the original vector after normalization
cannot exceed the norm of the original positive low-band
projection, simply by Hilbert–Schmidt Cauchy–Schwarz.
At a fixed physical separation \(s\sim N\), reweighting
\(|E|\le L/N\) relative to its contact spectral reference
costs at most \(e^{O(L)}\); (4) remains superpolynomial.
Allowing arbitrary degree or choosing a polynomial with
large maximum in the band cannot therefore give a
physical-scale lower for the original source. This does
not prohibit artificial amplification of a vanishing
vector if it is no longer a normalized test of the same
physical source.

The sequence need not solve the actual Ward tuning or
the renormalized propagator condition. In particular it
does not rule out an appropriately finer trajectory at
the pole. It proves that the correct **leading** additive
mass coefficient, the real unsigned contact, and the
true native short-time reflection machinery are
insufficient, together, for a nonzero separated odd
sector. A genuine same-source low marked measure or
stronger mass/heat control beyond leading order is needed.

## Quantitative requirement for a contact-anchored heat argument

Writing \(D_N(u)\) for (5) and \(G_0=\mathcal G_N(0)\),
the reverse triangle inequality in the actual positive thermal
Hilbert space gives
\[
       \sqrt{\mathcal G_N(u)}\ \ge\ \sqrt{G_0}-\sqrt{D_N(u)}.
\]
Thus to prove a separated target \(\mathcal G_N(u)\gtrsim a^p\)
by this contact argument alone, a sufficient *excess deficit*
is \(G_0-D_N(u)\gtrsim \sqrt{G_0}\,a^{p/2}\) with positive sign:
divide the deficit by \(\sqrt{G_0}+\sqrt{D_N(u)}\). In
particular a bound merely of the form \(D_N(u)\le
(1+o(1))G_0\) does not give it. On the actual leading-coefficient
sequence above, this excess deficit is superpolynomial at
the much earlier shrinking heat scale \(u_N a\), and at
every fixed positive separated physical time by (3).
Any finer-temperature proof based on this comparison needs
a genuinely new signed heat overlap, not the contact floor.
