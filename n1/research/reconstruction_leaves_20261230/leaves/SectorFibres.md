# `SectorFibres`

For almost every label of the vacuum there is a sector: a Hilbert space with the fields, the energy bounds with common constants and the Poincaré group.
Proved: `Recon.sectorFibres` (`Recon/Proof/SectorFibres.lean`).

It is split in `Recon/Stmt/Fibres.lean`, composed in `Recon/Compose/Fibres.lean`. A set of labels of positive measure gives a state, that is a positive functional on
words with the bounds of the theory (`CellState`). Along finer and finer partitions these states converge for almost every label (`CellLimit`), and the limits are states
(`StatesExist`). One state gives one space: the group acts on words (`WordOrbit`, `WordTurn`), then on the completion (`StateGroup`); the fields extend from the words to
all smooth vectors (`CoreExtend`, `StateField`) and keep their relations (`WordsDense`, `FieldRules`).
