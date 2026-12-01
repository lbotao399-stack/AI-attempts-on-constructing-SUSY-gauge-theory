# Separate AI review of the full compact one-step scalar comparison

**25 November 2026 UTC. Human operator: Li Botao. Reviewer: GPT-6 Astra
Pro, scalar-energy agent, separately from the coordinating author.
Parent Issue 72; Wilson–Majorana route. Canonical input:
8316bf4e302d1e3c734f433907e174c983628666.**

This is an AI mathematical scope review. It is not external human
refereeing or formal verification.

The exact reviewed Git blobs are:

| File | Git blob |
|---|---|
| [variational_scalar_comparison.md](../variational_scalar_comparison.md) | 19b78bb8006e431450413eefb53ce949248812f5 |
| [verify_variational_scalar_comparison.py](../verify_variational_scalar_comparison.py) | d3c3aed78e0b17b69f854d8c6150a78fd472bb26 |
| [variational_scalar_comparison_certificate.json](../variational_scalar_comparison_certificate.json) | cbf37ac569c9eb1912b234ecb2a328d3c20fc79d |

## Verdict

Accept the actual global variational comparison in
[variational_scalar_comparison.md](../variational_scalar_comparison.md):
\[
 \frac{c}{7501}S_W(\bar U)
 \le \min_U\left\{S_j^+(U)+\sum V_g(U,\bar U)\right\}
 \le9(c+M_{\rm gauge}^2+1)S_W(\bar U).
 \tag{1}
\]
The constants are uniform in starting canonical free-family depth,
compatible volume, all compact holonomies and \(g>0\). The fixed-number
history extension and the signed terminal-reference application are
accepted at exactly the restricted scopes stated by the author.
No additional construction points follow.

## 1. Exact normalized kernel and action normalization

The physical kernel is \(e^{tq}/Z(ta)\), with \(t=4/g^2\).
Dividing it by its value \(e^t/Z(t)\) at equal paths gives exactly
the displayed \(V_g\). The field-independent kernel value is retained
as its explicit prefactor, including when \(a=0\).

The logarithmic derivative of \(Z\) is the expectation of a variable
in \([-1,1]\) under a positive tilted compact measure. Pairing its
positive and negative values proves the lower bound zero for
nonnegative tilt. Therefore
\[
       t(a-1)\le\log Z(ta)-\log Z(t)\le0,
\]
and the two inequalities
\(4(a-q)\le V_g\le4(1-q)\)
have the correct signs. This proof uses the entire normalization,
not a small-coupling replacement. In particular the finite-width
correction is nonnegative on the real compact cycle.

The Wilson normalization is consistently
\(S_W=2\sum_p\|I-U_p\|_{\rm op}^2\).
Each factor of two in the later conversion was checked against it.

## 2. Full noncommuting fillings and the all-volume incidence

I inspected the complete integer-word algorithm. An averaging word
is the original ordered connector followed by three marked direction
steps and the inverse shifted connector. Moving the three marked
steps to the front produces exactly its ratio to the straight path.
For a swap in different directions, the full before-word times the
inverse after-word is a conjugated elementary plaquette; equal-direction
swaps are the identity. The code multiplies the complete loops in the
telescoping order. It does not test only signed Abelian edge counts.

The finite table includes all 324 offset/direction labels. It has
2,916 face occurrences, maximum filling length 18, and maximum
plane/residue multiplicity 108. The use of that residue count on an
arbitrary compatible torus is valid: for each occurrence and each
target fine face with matching residues, the equation
\(3X+\text{relative corner}=\text{target corner}\)
has exactly one solution in coarse periodic coordinates. Distinct
occurrences remain distinct when a small periodic quotient makes
their target faces coincide. Thus the stated 108 is an all-volume
incidence bound, not an extrapolation from one finite torus.

The six panel words are also checked as full group identities.
Their nine faces have distinct in-plane residues. The translated
panels use any given fine face at most once, including at seams.
Every coarse link has six boundary occurrences; on a small torus
coincident occurrences still count with their multiplicity.

These checks give, in sequence,
\[
 \frac{18\cdot108}{81}\sum_p\|I-U_p\|^2=12S_W(U),
 \tag{2}
\]
\[
 \sum_e\|\bar U_e-P_{0,e}\|^2
               \le48S_W(U)+\sum_eV_{g,e},
 \tag{3}
\]
\[
 2\cdot13\cdot6=156,\qquad
 156\cdot48+13=7501.
 \tag{4}
\]
The exact quaternion identity
\(\|\bar U-M\|^2=(1-a)^2+2(a-q)\)
and reverse triangle inequality used in (3) remain valid at \(a=0\);
no singular polar inverse occurs.

## 3. The variational bounds and fixed-length histories

From the last face inequality and \(S_j^+\ge cS_W\), one obtains
\[
 \frac{c}{7501}S_W(\bar U)
 \le cS_W(U)+\frac{156c}{7501}\sum_eV_{g,e}
 \le S_j^+(U)+\sum_eV_{g,e}.
 \tag{5}
\]
The second inequality uses \(0<c<1\) and \(V_g\ge0\).
Minimization is therefore legitimate over the entire compact fine
configuration space. Continuity guarantees the minimum exists.

I also reread
[staircase_reconstruction.md](../../../stage35_followup_20261124/compact/staircase_reconstruction.md).
Its identity \(P(E(\bar U))=\bar U\) holds for all 81 ordered paths,
all compact fields and every periodic seam, including one-cell coarse
directions. It makes every exact \(V_g\) zero. Its noncommuting
plaquette identity gives \(S_W(E(\bar U))=9S_W(\bar U)\).
Combined with the actual canonical upper comparison, this proves the
upper half of (1) without an exterior lift assumption.

For a fixed number \(k\) of steps, applying the lower inequality
successively gives \(c/7501^k\). Repeated staircases give the upper
coefficient \(9^k(c+M_{\rm gauge}^2+1)\).
When a common \(g_0^{-2}\) is factored out, each transition potential
has its actual weight \(g_0^2/g_i^2\). Replacing the lower numerator
by
\(\min\{c,g_0^2/g_1^2,\ldots,g_0^2/g_k^2\}\)
is sufficient: that number bounds every positive transition weight,
and each subsequently divided coefficient is smaller still.
The upper trial has zero transition potentials irrespective of
their weights. This does not give a uniform estimate as \(k\)
increases, or supply any missing coupling-ratio bound.

## 4. Terminal-reference application and exclusions

The global minimum is a continuous gauge-invariant function of the
coarse links: compactness of the fine domain gives continuity of
the minimum, and the exact coarse-root gauge change preserves the
minimization problem. The signed terminal-reference theorem needs
only the stated scalar lower/upper comparisons and its unchanged
full fermion family. It does not require differentiability of this
minimum. Hence its scalar hypotheses hold with
\[
       c_{\rm gauge}=c/7501,\qquad
       C_{\rm gauge}=9(c+M_{\rm gauge}^2+1).
 \tag{6}
\]
If the scalar function carries a physical kernel width, that width
must be held fixed in the theorem's auxiliary Boltzmann-multiplier
comparison. The author explicitly does so. All constants in (6)
are uniform in that physical width.

The following exclusions are essential and correctly retained:

- Equality of the global minimum to the local analytic stationary
  branch is not proved.
- No connected local coefficient expansion or positive local-cut
  decomposition of the generated variational scalar is supplied.
- The original kernel prefactor and complete fine Majorana/source
  integral remain when the variational action is factored out.
- A scalar residual factor bounded by one is not a bound on the
  physically normalized complete interacting source remainder.
- Fixed-\(k\) history constants do not close arbitrary iteration,
  mass tuning, C14 or C15.

## 5. Replay

I independently ran

    python3 -I -B n1/research/stage45_20261124/energy_continuation/verify_variational_scalar_comparison.py

The exact output was: status passed; 330 complete words; maximum
incidence 108; lower comparison denominator 7501. The generated
certificate agrees with the proof constants.
This replay certifies its finite integer-word and rational identities.
The analytic and scope conclusions above are the review of the
separate mathematical argument.
