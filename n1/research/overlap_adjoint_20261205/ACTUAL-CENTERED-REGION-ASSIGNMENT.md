# Correct native assignment and centered regional ownership

The regional hybrid uses the actual **centered fine** field, not the
uncentered Paper field. The original source
`n1/research/native_referee_source_packet229_20261231/ActualOccupiedCenteredCellCoordinateChart432.lean`
(blob `3341042a195a768a47af7ea69fa627e5a4836148`) defines, with
(c=(L-1)/2), the fine shift (s=cut_F+1-c), centered coordinate
(e'=e-s), and centered cut (cut'_F=cut_F-s=c-1).
The actual site equivalence is (x\mapsto x+cut_F+1), so
[
\operatorname{siteEquiv}(cut'_F)(x)=x+c
=\operatorname{actualCenteredFineCoord}(cut_F,
\operatorname{siteEquiv}(cut_F)(x)).
]
The inverse decoder is exactly the original transformed read:
[
\operatorname{siteEquiv}(cut'_F)^{-1}(e')
=\operatorname{siteEquiv}(cut_F)^{-1}(e'+s).
]
Both equations apply componentwise on the actual periodic lattice and
to the positive stored start of a signed step (the negative step
first moves to its predecessor). No second parent or AP sign enters.

The previous compiler passed the **uncentered** cut to the region pad,
its owner-projection margin, its stored-query decoder, and its physical
hit predicate, although the hybrid Fσ/Vstar was centered. This can
change which physical native link is declared or which original owner
gets a regional hit. The corrected compiler uses one literal
`regionCutF=actualCenteredFineCut N L cutF` at all of those call sites.
The ordinary raw graph and unrelated native physical read decoders
still use their original uncentered Paper cut.

The actual native repair mask is now a deterministic source:
[
assigned=\{e=(x,\mu):
 (\operatorname{siteEquiv}(cut'_F)(x),\mu)\in Declared\}.
]
It is a required equality in the fresh stage legality, not an
independent mask parameter and not a numerical nonzero filter. The
same Declared drives the owner-region partition and original
priority/tie order. A complete owner-free regional/ordinary read
cannot belong to this assigned mask: every declared link lies in a
selected seed's actual pad, hence its true projected physical
endpoint read intersects that seed's original H500 owner hull.
The existing owner-join lemma then contradicts owner-free class.
The last implication needs the actual complete graph-read membership
and the genuine selected owner roster, not merely the mask equality.

The finite compiler and the two native chart equations remain
source-only pending the imported historical Lean closure. The
separate exact modular diagnostic tests all native link-start cases
at chosen odd L and even M and all physical cuts, including negative
predecessors, inverse reads, membership and the old wrong-cut witness.
This correction changes the fresh pre-fit source; it does not claim
equivalence to a previously selected numerical regional law.
