# Xu-gap D3 actual native time derivatives and graph cutoff tails

Research-only supplement to #1124, with the same spectral Hilbert space, actual H and common smooth domain, based on the pinned #1097 donor.

* Construct literal bounded native blocks from the original smooth operators and estimate (13), with nested left and right cuts.
* Transfer the original finite block time-derivative identity through the same continuous scaled first spectral moment and extend it to the common smooth domain.
* Prove the iterated time-derivative family EnergyRegular property from the native derivative block identity and strong eventual estimate (14). This supplies the first graph commutator estimate (16) through GraphPower.
* The actual spectral cutoff tail supplies the second estimate (16), for every graph derivative order, with one inverse power of the cutoff and two additional graph powers on the input.

These are transfer theorems with the explicit original source conditions, including the actual generator scaling and time-translation sign. The full doubled regular representation, local positive contractions, (15), actual physical-source instantiation, H1/U1 and any score change remain separate.

Run `python3 verify.py --project ../mass_gap_formal_20261227` after building the pinned donor modules. The verifier checks the 230 earlier declarations from source-blob pins and 15 new declarations in 7 modules using actual separate imports and trust level zero.
