# Native temporal plaquette stars: exact Haar symmetry compression

Same N6 nonwrap temporal links and identity spectators as TWO_LINK_SEPARATOR.md,
native #53 9862aa2a5fe6493ebf35960501100dab6570dc5f. Three-link extension
takes spatial neighbors x±e1 of the central link at x; their endpoints
are distinct, each shares one plaquette with center, and they do not
share a plaquette with each other on N6. For k=1 or2 leaves r_i,
exact conditional beta8 density is
 e^-(48+40k) exp[(48−8k)q0 + 40 sum r_i0 + 8 sum q·r_i].
There are respectively 11 or 16 affected plaquettes.

Haar integration of any center field h yields
 Z(u)=Σ_{n>=0} u^n/[n!(n+1)!],  u=|h|²/4.
All four normal coordinates collapse to one invariant. A central selected
native Wilson bond entry is -R00(q), where R00=2(q0²+q1²)−1. Its radial
insert integral (for R00) is
 2 Z'(u)+(h0²+h1²)Z''(u)/2−Z(u)
 = [(h0²+h1²−h2²−h3²)/4] Z''(u)
by u Z''+2Z'=Z. Derivative series satisfy
 Z^(j)(u)=Σ u^n/[n!(n+j+1)!]
with recurrence a_(n+1)/a_n=u/[(n+1)(n+j+2)]. For u<=576 (|h|<=48)
a geometric ratio after degree 180 gives absolute radial value and
second-derivative remainder <1e-150. star_elimination.py checks eight
rational exact compressed vs raw monomial degree-12 sums, including
pinned native h for two and three interacting links. Holding opposite
or equal spatial directions of leaves at the same q0=3/5 changes the
center-eliminated partition by a strict factor about 6.40623. Thus even
correct radial compression still induces a real leaf separator coupling.

For the two/three full local star factors, reverse elimination order:
integrate leaves conditioned on q, then the remaining center. Every
leaf has h=40e0+8q, so u=416+160q0 and the residual integral is one-dimensional
 e^-(48+40k) ∫ e^((48−8k)t) Z(416+160t)^k dH_S³(t).
The numerator for R00(q) inserts (4t²−1)/3 by averaging the other three
quaternion components. Use exact scalar moments μ0=1, μ2j+2/μ2j=(2j+1)/(2j+4),
and zero odd moments. With radial degree 110 the separator after leaf
elimination needs 111/221 scalar coefficients (k=1/2), rather than a
generic degree-220 raw-coordinate polynomial on two links. This is an
exact symmetry compression for this star, not a generic separator rank
bound. Truncate the small center exponential at 225 and bound remainder
by its geometric positive-absolute tail; bound the common e^(48+40k)
through degree 420 and reciprocal enclosure. The leaf approximation is
pointwise positive and <=exact on u>=0, and the omitted radial factors
cost <=2 times the uniform rational tail in physical weight (the
remaining exponentials cancel against the prefactor). Exact signed
partition and raw mark intervals both have width <1e-50 (see replay).
No whole lattice integrates; no assertion of sparse global rank.
