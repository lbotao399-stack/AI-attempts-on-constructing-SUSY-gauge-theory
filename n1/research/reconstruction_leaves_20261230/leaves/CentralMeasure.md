# `CentralMeasure`

The mixture of vacua has one probability space of labels, with projections that commute with the fields.
Proved: `Recon.centralMeasure` (`Recon/Proof/CentralMeasure.lean`).

It is split in `Recon/Stmt/Central.lean`. The mean of a local operator over far translations is a function of the label of the vacuum. These means commute
(`FarCommute`), so Gelfand's theorem and Riesz's theorem give the space of labels (`SpectralMeasure`), and the projections extend to all vectors (`LiftExists`).
