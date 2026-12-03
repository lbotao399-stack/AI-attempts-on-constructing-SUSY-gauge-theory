# Two trace-free gauge-source rows test an independent-cutoff staircase comparison

Local companion proof for Renko6626, Issue 300, PR 303 at
`8f245d4e26a0c61e61194fb3dd8045548a747ab8`. OpenAI Codex calculation,
with separate OpenAI Codex scope review by the source-audit agent on
December 3, 2026. Under the stated bare path-transport rule, the coarse
moment is identically zero at all parameters for which its original
signed normalization exists. The tilted fine moment is bounded away
from zero uniformly in the mesh and volume in one fixed strong gauge
coupling, heavy gluino region. The marks are finite Wilson gauge words
with no local identity component in their specified difference. They
are not identified here with any particular renormalized continuum field.

## The common physical roster

At each site of the coarse mesh \(a=9h\), let \(P_i(x)\) be the mean
of the two normalized elementary fundamental Wilson plaquette traces
in the positive time and \(+i,-i\) spatial directions. Use the two
specified gauge-invariant source rows
\[
 A=P_1-P_3,\qquad B=P_1-2P_2+P_3.
\]
Each row cancels an arbitrary common additive identity on the three
plaquette components. For the smeared two-point reading use nonnegative
unit-integral smooth compact profiles \(f,g\). Each depends radially
on the three spatial coordinates in its interior chart, with time
support in one of two disjoint fixed physical slabs. Take a cubic
spatial torus and centers on its spatial origin, lifting all marks into
one chart. The temporal direction is AP and the three spatial directions
are P. The proper signed permutation swapping spatial axes 1 and 3
and negating axis 2 preserves the original measure, the seam, the source
weights and all finite calibration parameters that are isotropic under
this symmetry. It sends \(A\) to \(-A\) and \(B\) to \(B\); averaging
the two directed plaquettes in \(P_i\) handles the sign of an axis
without translating the anchor. Consequently the original signed
normalized reading \(T_a(A(f)B(g))\) is zero, including when its
gauge/fermion action is independently initialized. This is a full
two-slot identity after smearing for every cubic coarse volume with
the stated symmetry and nonzero original partition function. No
uniform positivity is needed on the coarse side.

Now set
\[
 R=\operatorname{diag}(1,M/9),\quad
 M=\begin{pmatrix}1&-8&-4\\-8&1&-4\\4&4&-7\end{pmatrix}.
\]
The spatial block is the product of the half-turns about the axes
\(v=(1,1,1)\) and \(w=(1,1,-1)\); their numerator matrices are
\(2vv^T-3I\) and \(2ww^T-3I\). Thus \(R\) is a proper rotation,
time-fixed and compatible with a two-step ternary fine mesh and
the original AP character. Under quaternion conventions a Spin lift
is the diagonal pair given in each factor by the product of the
pure-imaginary normalized quaternions along \(v,w\). Either lift
has identical action on these even gauge words.

On the independent fine law of spacing \(h\) test the literal
commensurate prescription. The positive coarse time path runs for nine
fine temporal steps. For direction \(i\) use one monotone fine spatial
staircase from zero to the \(i\)-th column of \(M\). Its translates are
used at the two temporal endpoints; use translated reverse paths for
negative directions. Four sides give a bounded fundamental Wilson loop.
This sends a mark anchored at \(x\) to its staircases at the fine site
\(Rx\). Carry the exact same two source rows, signs, ordering and weights
\(a^8 f(x)g(y)\); multiply by the fine theory's own normalized signed
law. The three spatial path lengths are \(\ell_1=13,\ell_2=13,\ell_3=15\).
Conventions for the original action, gauge words and change of cutoff
are given in the [finite conditional argument](staircase.md). The
[pinned source dictionary](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/724a2c5c7779f23ca1ae4438220ff155008e53eb/n1/research/stage35_followup_20261124/sources/wilson_source_compatibility.md#L14-L52)
specifies the regulated source class, including bounded gauge
spectators, on its own mass interval. The estimate below is proved
directly on the stated heavy-mass region.

## The first signed coefficient at the fine cutoff

Take at least 1500 fine sites per period and cyclic temporal separation
of anchor slabs greater than 700 fine steps. These are eventual
conditions at fixed separated physical supports and expanding or
sufficiently large fixed physical periods. Around the two anchors take
the fine-coordinate cubes of radius 300. Integrate their interior
links \(E\) conditionally on the exterior in the original fine Wilson–
Majorana law. The bounds in the companion proof hold here with
\[
 b=8\cdot601^4,\quad H=6b,\quad r=24b ,
\]
where \(b\) bounds the link count, \(H\) bounds the number of incident
plaquettes, and \(r\) bounds the rank of a change of the Wilson hopping
matrix within the cubes.

For each sign choice of pair \(i,j\), center flips on the integrated
links force the odd-multiplicity gauge-action plaquettes to fill the
two Wilson loops over \(\mathbb F_2\). At orders through 270 every
component touching a mark lies within the chosen cubes. Projection
into each time-space plane and the distinct time slabs require at least
\(9(\ell_i+\ell_j)\) faces for the pair, exactly as for the two smaller
stencils in the companion proof. The corresponding ribbon pair attains
the bound, so it is an actual minimum. Every magnitude used here is
strictly below the area of the complementary filling in a projected
period torus.

At minimum, all faces are temporal-spatial. There is a unique such
filling. For each unoriented spatial edge \(e\) denote the occupancy
of its vertical face above slice \(t\) by \(s_t(e)\in\mathbb F_2\).
Its contribution to that edge's horizontal boundary at \(t\) is
\(s_t(e)+s_{t-1}(e)\). The prescribed top and bottom paths therefore
fix \(s_t(e)\) up to a constant in \(t\). For the two canonical ribbons,
the occupancy on a given edge is present in at most 18 time slices.
Adding the constant one would require at least \(N_t-18>270\) faces on
that single edge. Thus both ribbons are forced. This also shows there
are no additional numerical factors from distinct minimizing
surfaces. Each monotone spatial path is simple, so its product with
the time interval is an embedded tiled disk. Its normalized Haar
factor is \(4^{-9\ell_i}\) by the edge integrations and Euler identity
in the companion proof. The disks of the two marks are disjoint.

For \(i,j\in\{1,2\}\) the minimum order is 234. If either column is
column three the minimum is 252 or 270. At the first allowed order,
the coefficient of the full conditional numerator at product Haar is
therefore
\[
 (1+0)(1-2)4^{-234}=-k,\qquad k=4^{-234}.
\]
The sign averages in \(P_i\) preserve each corresponding coefficient.
The calculation uses the signed linear combination of the original
marks; it does not estimate every orientation by its absolute value
before this sum.

## Mesh-independent quantitative bound

On the fine law take \(D=dI-K\) with original onsite Pfaffian orientation.
For \(d>4\), the original Pfaffian has a constant positive sign for all
gauge fields. Conditional on the exterior at \(\beta=0\), its normalized
density relative to product Haar in \(E\) differs from one in sup norm by
at most \(e^\delta-1\), \(\delta=4r/(d-4)\), from the rank and trace-log
estimate in the [two-box proof](staircase.md). This comparison preserves
the original Pfaffian; no modulus is substituted. Center invariance is
exact at any mass prior to division, so all lower coefficients still
vanish under this conditional weighting. The first coefficient differs
from \(-k\) in absolute value by at most
\(8(e^\delta-1)\), since the product of the two absolute coefficient
sums is eight and all normalized fundamental traces have magnitude
at most one.

Set
\[
 d_*=4+128r/k,\qquad
 \beta_*=\min\{(2H)^{-1},\;k\,235!/(512H^{235})\}.
\]
If \(d\ge d_*\), then \(\delta\le k/32\) and the first coefficient
is at most \(-k/2\). In the conditional numerator the tail past
degree 234 is bounded absolutely by
\(8e^{\beta H}(\beta H)^{235}/235!\le k\beta^{234}/32\) for
\(0<\beta\le\beta_*\). The fine conditional denominator lies in
\([e^{-\beta H},e^{\beta H}]\) and is positive. The conditional fine
reading for every pair of admissible anchors is at most
\(-15k\beta^{234}/64\), uniformly in its actual exterior configuration.
Average over that exterior and take the prescribed nonnegative
weights. Since their total tends to one, for all sufficiently small
\(h\) the result is
\[
 T_a(A(f)B(g))-
 T_h\big((RA)_{\rm staircase}(Rf)(RB)_{\rm staircase}(Rg)\big)
 \ \ge\ k\beta^{234}/16 .
\]
The right side is strictly positive for one fixed admissible
\((\beta,d)\) on every fine mesh. The original coarse isotropic bare
coupling and mass may even be adjusted arbitrarily so long as its
signed normalization exists; its first reading stays exactly zero by
symmetry. A common nonzero scalar normalization of the specified
coarse rows cannot change this zero.

The two trace-free rows are individually insensitive to common scalar
identity mixing. Their tilted expectations can each be nonzero, so
the displayed full two-slot bound includes disconnected contributions.
Orientation-dependent anisotropic counterterms, finite mixing of
plaquette and other local spin-tensor rows, and interacting critical
trajectory comparison remain separate physical questions. The proof
does not give a continuum connected stress two-point defect. It
rules out claiming that commensurate alignment plus literal path
substitution controls even this fixed separated bare source comparison
uniformly on a parameter set containing the stated heavy regime.

The source-audit reviewer independently checked the spatial symmetry,
the three minimal areas, uniqueness of the temporal-sheet filling,
the Haar coefficient and its sign, both coefficient sums, and the
identity-mixing scope. The [exact geometry and constant checker](check_staircase.py)
is run with `python3 -I -B check_staircase.py`; it does not numerically
integrate a large gauge lattice or establish a tuned hierarchy.
