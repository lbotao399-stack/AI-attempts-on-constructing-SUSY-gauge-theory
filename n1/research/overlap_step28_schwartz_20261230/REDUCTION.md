# Exact reduction of the fine gauge integral

[Guide](README.md) · [Relative gauge](FOREST.md) · [Auxiliary marked sources](PUSHDOWN.md) · [Numerator bounds](MINORS.md) · [Chiral pair matrices](PLAQUETTES.md) · [Axial contacts](CONTACTS.md) · [Reproduction](VERIFY.md)

At finite $N$ the gauge background used by the overlap operator and the
plaquette variables used by all the insertions can be exposed as
**independent coordinates of the original Haar integral**. This leaves
one scalar marginal weight to compute. It still contains the full
effect of the other fine links and couples the exposed variables.

[Tree coordinates](TREEHAAR.md) give another exact formula
when the conditional variable is the coarse gauge field alone.
They remove 15 anchored gauge matrices per cell for invariant
marks and retain the 45 free links.

## The retained variables

Write $s_x=2x+1$ componentwise on the $2N$ lattice. Retain the
following tuple $X=(V,P)$.

\[
 V_{xi}=U_{s_x,i}U_{s_x+e_i,i},\qquad
 P_{x,ik}=U_{s_x,i}U_{s_x+e_i,k}
    (U_{s_x,k}U_{s_x+e_k,i})^{-1},\qquad i<k .
\]

There are four coarse links and six oriented squares per coarse site.
[`joint_law`](ChargeLimit/HaarLiteral.lean) proves that the pushforward
of normalized product Haar is the product of normalized Haar measures
on **all** these entries. This holds on the torus even at $N=1$.
The proof does not change the fermion boundary conditions.

The slots used to prescribe $V$ are $(s_x+e_i,i)$.
Those used to prescribe $P$ are $(s_x+e_i,k)$ with $i<k$.
In $s_x+e_i$ there is just one even coordinate, so equality of two
such sites forces equality of the displaced directions. Cancellation
then gives equality of their coarse basepoints. The reverse link
$(s_x+e_k,i)$ and the links starting directly at $s_x$ are untouched.
[The index proof](ChargeLimit/HaarIndex.lean) uses parity modulo two
on the finite torus, including across the seam.

## Reconstruction and the measure identity

For any family of selected links, consider exposing each of them as
$L_e(U)U_e R_e(U)$, where $L_e,R_e$ depend only on unselected links.
[`Chart.fill`](ChargeLimit/HaarChart.lean) writes the value
$L_e(U)^{-1}W_e R_e(U)^{-1}$ into the slot. Reading back the exposed
coordinates gives $W$ exactly. With an independent Haar array $W$,
the rebuilt background has the original product law. The proof uses
[Haar uniqueness for right translations](ChargeLimit/HaarShear.lean),
[resampling](ChargeLimit/HaarResample.lean) and
[a skew product](ChargeLimit/HaarFactor.lean).

Apply this first to the coarse links and then to the plaquettes.
The second stage leaves $V$ fixed. For an auxiliary fine background
$H$, [`rebuild`](ChargeLimit/HaarReduce.lean) satisfies

\[
  \operatorname{retain}(\operatorname{rebuild}(H,X))=X,\qquad
  \operatorname{rebuild}(H,\operatorname{retain}(H))=H.
\]

For any integrable scalar observable $G$,
[`disintegrate`](ChargeLimit/HaarDisintegrate.lean) gives
\[
  \int G(U)\,dU =
    \int dV\,dP\int dH\,G(\operatorname{rebuild}(H,(V,P))).
\]
Redundant coordinates of $H$ integrate out with mass one.

## What changes after weighting

Set
\[
  w_{\rm eff}(V,P)=
   \int W_{\beta,c}(\operatorname{rebuild}(H,(V,P)))\,dH.
\]
[`actionWeight`](ChargeLimit/HaarWeight.lean) is continuous,
nonnegative and positive at the identity. Its value is strictly
positive [exactly when](ChargeLimit/HaarSupport.lean) some fine
configuration with those retained variables has strictly positive
Wilson weight. In particular nonzero weight implies `Regular V`
and passes on the mod-four index property whenever the original
cutoff has it.

The normalized vacuum density before dividing by its total mass is
\[
 w_{\rm eff}(V,P)\,
 \operatorname{Re}\!\left(
      \frac{\operatorname{Pf}(C D(V))}{\operatorname{Pf}(C)}
                   \right).
\]
[`Haar.mean`](ChargeLimit/HaarMean.lean) divides by its strictly
positive total mass. The positive scalar law has support containing
a neighborhood of the identity pair. The construction supplies no
factorization of this weighted law and no reflection positivity
claim for the Grassmann observables.

## Equality with the article

Reversing a plaquette inverts its group element and a repeated
direction gives the identity. Thus the retained $P$ determines
every lattice letter. [`literal_eq` and `complete_eq`](ChargeLimit/HaarWords.lean)
cover arbitrary lists, including repeated sites. The fermion operator
uses only $V$. For such an observable $O$ the numerator becomes
\[
  \int dV\,dP\,w_{\rm eff}(V,P)\,
   \operatorname{Berezin}\bigl(
      \operatorname{gaussian}(C D(V))\,O(P)\bigr).
\]
[`numerator`](ChargeLimit/HaarEliminate.lean) uses integrability of
the original weighted observable. There is no division by a
fixed-configuration Pfaffian, which can vanish. The denominator is
obtained from $O=1$ with the original Berezin orientation.

[`Haar.table_eq`](ChargeLimit/HaarLattice.lean) proves equality to
`Paper.latticeCorrelation` for arbitrary arity, spacing, coupling,
mixing matrix and joint test, without assuming an index window.
The remaining analysis must control the $N$-dependent weight and the
signed moments. An exact finite reduction alone gives no uniform
bound on their normalized continuum limits.
