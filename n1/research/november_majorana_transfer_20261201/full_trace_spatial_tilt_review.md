# Independent review of the full Wilson trace and simultaneous spatial tilt

1 December 2026 UTC. Reviewer: ChatGPT GPT-6 Astra Pro,
/root/construction_review. The full-trace improvement was proposed by
/root; the simultaneous spatial tilt was developed by /root/chiral_transfer
and /root/qcd_transfer. This review does not claim authorship of those
results. Internal AI review; no external refereeing or formal verification.

**Decision: accept the full-operator trace bound and simultaneous-tilt
pressure estimate at the stated original domain.** I also read the complete
magnetic composition and checked its arithmetic and unchanged normalization.
This review binds the final proof file simultaneous_spatial_tilt.md,
SHA256 4d1f6e253bde3b337bb043e64e761fefca64937bb17e30691dc0a3b98c4cc390.
The final integration change renames its sole source-manifest reference
from source_manifest.json to spatial_tilt_sources.json. I reversed that
one reference and recovered the previously accepted proof hash exactly:
4234e7218f70c7c56c315ad178de46591c707e041cc6f294d894b32df3a06dfb.
All other proof bytes are unchanged.
The only clarification requested during review was to say that one half
of each bracketed directional pair is unitary; the factor one half is
already present in the operator definition. All equations were unchanged.

## Inputs independently read

- The original lower partition theorem at main
  85526eb1237315a51e674408f064023da3a32b7a,
  n1/research/stage45_curved_20261124/mass/wilson_mass_normalization.md,
  Git blob 4ee9b8002ebc3b729d54cf3f2a25879079a0f901, equations (1)–(7).
  The proof compares complete Fock densities at two masses and takes
  the full large-mass polynomial limit. No state is removed.
- The original signed spatial pressure/convexity and pure-gauge
  convolution calculation at b67367dc14f178fc21b122bad062671ed8113830,
  n1/research/wilson_signed_magnetic_contact/README.md,
  Git blob 0abbd3a91a4703fc628123cb4ee857b5f7d7bd21, sections 1 and 3.
  Both exact remote blobs were fetched independently and matched.
- The complete magnetic-source square and paired thermal row calculation
  in the source cache were read separately. The newer scalar constant
  31/(60t) is assigned to /root/qcd_transfer's source review.

The domain is the original periodic spatial, antiperiodic temporal
Wilson–Majorana theory, \(3\mid N\), \(N\ge36\), \(|m|\le1/2592\).
The pressure argument also holds before imposing \(\beta=4\log N\).

## 1. Full trace calculation

There are \(12V\) original Majorana coordinates. In the complete Wilson
operator, each linear nearest-neighbor shift has zero diagonal trace.
Mixed-direction products of two shifts also have zero diagonal trace.
No such path closes on any admitted torus.

For the same direction, expanding the full hopping pair times its
adjoint and using \(\gamma_\mu^\dagger=\gamma_\mu\),
\(\gamma_\mu^2=I\), and the unitarity of the complete gauge shift gives
the identity operator. The cross terms vanish because
\((I-\gamma_\mu)(I+\gamma_\mu)=0\); this is an operator identity within
the original Wilson term, not a selection of spinor components.
All four directions remain. Therefore
\[
\operatorname{Tr}(D_W^\dagger D_W)
=12V\big[(m+4)^2+4\big].
\]

For the complete canonically oriented Pfaffian, determinant
arithmetic–geometric mean on the full \(12V\)-dimensional operator gives
\[
\left|\frac{\operatorname{Pf}(CD_W)}{\operatorname{Pf}C}\right|
=\det(D_W^\dagger D_W)^{1/4}
\le
\left[\frac{\operatorname{Tr}(D_W^\dagger D_W)}{12V}\right]^{3V}
=\big[(m+4)^2+4\big]^{3V}.
\]
The inequality remains valid at singular configurations, where its
left side is zero. No inverse, Pfaffian sign assumption, field omission,
or alteration of the thermal seam occurs.

Combining this upper bound once with the imported original lower bound
\[
Z_m\ge(1+m)^{6V}Z_{\rm gauge}
\]
has the mass factor
\[
\left[\frac{(m+4)^2+4}{(m+1)^2}\right]^{3V}.
\]
Its base has derivative
\[
\frac{d}{dm}\frac{(m+4)^2+4}{(m+1)^2}
=-\frac{2(3m+16)}{(m+1)^3}<0
\]
on the entire cap. The exact uniform maximum is thus
\[
\frac{10367^2+4\cdot2592^2}{2591^2}
=\frac{134348545}{6713281}.
\]

## 2. Correct pressure direction and pure-gauge cost

Use the inherited \(S_{\rm sp}\), the sum of all three spatial
plaquette orientations on one slice. The physical deformation
\(h=-3\beta/4\), repeated on all time slices, changes all their
couplings to \(\beta/4\). Temporal coupling and the full Majorana
action stay fixed.

Convexity of \(\log Z_m(h)\), with derivative
\(-N\langle S_{\rm sp}\rangle_m\) at zero, implies
\[
\frac{3\beta}{4}N\langle S_{\rm sp}\rangle_m
\le\log Z_m(-3\beta/4)-\log Z_m(0).
\]
The inequality has this direction. It bounds the original untilted
expectation; no positivity of the joint spacetime Pfaffian measure is
assumed.

For the pure-gauge comparison, reducing one plane's coupling by four
costs at most \(4^{3V/2}\). The source's convolution proof remains
valid with positive anisotropic coefficients in every other plane:
quantize in a direction belonging to the plane currently changed,
leave its spatial multiplication factors identical on both sides,
and compare only the affected kinetic link convolution.

Perform the three changes successively. This gives \(4^{9V/2}\).
Only these pure-gauge costs are multiplied three times. The complete
fermionic upper/lower comparison was applied once, before these
pure-gauge rotations; the Majorana seam is never rotated.

Consequently
\[
\frac{\langle S_{\rm sp}\rangle_m}{N^3}
\le\frac4{3\beta}
\left[
3\log\frac{134348545}{6713281}+9\log2
\right]
<\frac{102}{5\beta}<\frac{21}{\beta}.
\]
The strict rational bound uses
\[
\log\frac{134348545}{6713281}<3,\qquad\log2<\frac7{10}.
\]
Independent exact rational checks, using positive Taylor partial sums,
give
\[
\sum_{k=0}^{10}\frac{3^k}{k!}
-\frac{134348545}{6713281}
=\frac{20244659889}{300754988800}>0,
\]
\[
\sum_{k=0}^{5}\frac{(7/10)^k}{k!}-2
=\frac{162857}{12000000}>0.
\]
Thus no decimal approximation enters the constant.

## 3. Source normalization and scope

The inherited complete magnetic square is
\(2\sum_{i<j}F_{ij}^{T}B_m^{-1}F_{ij}\), with all spatial and color
entries. Since \(B_m\ge(1+m)I\), and the full clover sum obeys the
original bound by eight times \(S_{\rm sp}\), its thermal mean is
at most \(16\langle S_{\rm sp}\rangle_m/(1+m)\).

The complete paired thermal derivative has an additional factor
\(1/(2N^3)\). With the inherited 13/(25t) scalar this yields
\[
-\partial_0^c\langle\chi^B,\chi^B\rangle_t
<
\frac{2184}{25(1+m)\beta t}.
\]
With the separately audited newer 31/(60t) scalar and the old complete
row budget, retaining the sharper pressure constant 102/5 gives
\[
0<-\partial_0^c\langle\chi^B,\chi^B\rangle_t
<
\frac{31}{5(1+m)t}
\min\!\left\{1,\frac{68}{5\beta}\right\}.
\]
Here (1632/5)(1/2)(31/60)=2108/25. At the original coupling and
time, the full-cap bound is at most 4097952/(64775 N log N).
The old 13/(25t) envelope instead yields 10608/(125(1+m) beta t),
which is stronger than the displayed 2184/(25(1+m) beta t) bound.
The final proof correctly records both. These compositions import the
newer scalar theorem; the full-trace and pressure conclusions above do
not depend on that update.

The result improves the existing inverse-coupling bound's explicit
constant. It supplies no sign for the original mixed Ward numerator,
no actual critical mass, and no uniform massless blocking induction.
It completes no new frozen leaf and justifies no score increase.
