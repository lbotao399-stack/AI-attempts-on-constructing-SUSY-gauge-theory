# Exact pointwise native cofactor and whole-cell D/B interval composer

Local stdlib-only. Source order is original #53 9862aa2a5fe6493ebf35960501100dab6570dc5f,
ward_ensemble/ward_sample.py L67–89, native N6 AP. Packet requires exactly the
reference origins 0,21,111,126 of the four-origin design, and all six atoms of
one original deck (electric/magnetic/full): chi0,chi1,T0,T1,S0,S1. Repeat for
additional decks. P and each input Q are NATIVE ORIENTED RAW cofactors on
the same field, not normalized by P at an endpoint. This module does not
authenticate field identity or the scientific promise of input enclosures;
the producer must independently pin hashes, path, and errors. It never
consumes or issues an ensemble/physical Ward acceptance tag.

JSON packet keys: scope=N6_AP_POINTWISE_ONLY, field (identifier),
deck, mass_cell=[l,r], P={mono:[...],remainder:e},
origins={...} keyed by the four exact origin labels. Coefficients are
rationals or [lo,hi] pairs in the power basis of t=(m−l)/(r−l) in [0,1].
No float inputs. The uniform remainder e is a nonnegative rational.
For each uncertain value, adding [-e,e] to every Bernstein coefficient
preserves the pointwise enclosure by the partition of unity; its implied
coefficient vector may depend on m, which causes no unsound assumption
of a fixed remainder polynomial in product/subdivision interval tests.
The parser rejects absent native origin/channel fields rather than
treating absent evidence as zero.

Average four native origin cofactors BEFORE making D and B. Multiply
Bernstein polynomials using binomial product weights and interval
arithmetic; gate both D and B by a convex hull plus optional exact dyadic
de Casteljau subdivision. Isolated positive endpoints do not certify the
interior. P must avoid zero on the entire cell to output normalized marks
or B/D (D must also avoid zero). With P nonzero, each D/B polynomial
carries common factor 1/P^2, which preserves respective signs. A raw
cofactor at P=0 is valid but is never reported as normalized there.
The ratio is fixed-field only. Progress on raw signs does not imply a
signed average or estimator of two independent physical fields.

Replay: python3 -B fieldwise_bernstein_test.py. Four exact adverse checks:
positive endpoints hide an interior D sign flip; raw D fixed sign does
not authorize normalization across P=0; average of per-origin D has the
opposite sign from correct determinant of averaged channels; missing
origin rejects. The genuine restricted native example uses the previous
two-link exact fields of NATIVE_MAGNETIC_SLICE.md, with four origin
sources and full spatial sink on the WHOLE high bare cell [508,509].
Exact clover enumerates all three other magnetic source rows as zero.
Neumann tail and positive raw Pf interval certify opposite four-origin
chi0 signs for the two fields; unmeasured T/S use conservative native
operator envelopes, and the gate correctly produces D,B UNKNOWN and
no ratio. Not small physical mass, no ensemble proof, no new factor
or sample, no coincidence inference or score. For external packets:
    python3 -B fieldwise_bernstein.py packet.json --depth 4
