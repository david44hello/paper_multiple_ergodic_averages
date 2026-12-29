# Checking the Spatial comparison

Run these commands from `lean/` in a fresh checkout with Elan, Git, Bash,
GNU coreutils, GNU grep and Python 3.11 or later. Lake uses the Lean 4.37.1
[toolchain](../lean-toolchain) and the [Mathlib manifest](../lake-manifest.json)
for v4.37.1 at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`.
Comparator comes with this toolchain. The [Lake project](../lakefile.toml)
builds both sides.

```sh
./scripts/check.sh
```

The script checks the listed SHA-256 digests, scans the local Lean sources,
builds `Spatial`, `Challenge` and `Solution`, runs [PrintAxioms.lean](../PrintAxioms.lean)
and invokes `lake --no-cache comparator --config=comparator.json`.
Look for `Your solution is okay!` and exit status zero. The script checks
the digests again before it exits.

[Challenge.lean](../Challenge.lean) gives the statements with open proof
bodies. [Solution.lean](../Solution.lean) imports the proofs.
[comparator.json](../comparator.json) names the targets and permits only
`propext`, `Classical.choice` and `Quot.sound`. The axiom report lists
kernel dependencies. Read the theorem types for hypotheses and the
[claim map](../CLAIM_MAP.tsv) for the correspondence with the paper.

## Additional kernels

```sh
./scripts/check.sh --extra
```

This runs a separate comparison with the Lean default kernel and explicit
commands for `leanchecker-paranoid --from-export`, `lean4lean --import`,
the bundled NanoDa, `con-leche --jobs=1` and `con-ron --jobs=1`. To include a
second NanoDa run, set `NANODA_BIN` to the absolute path of the standalone
0.4.32 executable. Both versions use the same checker implementation.

The script writes the temporary configuration and log under `.lake/` and
requires an acceptance line for each requested kernel. These checks cover
Comparator's solution export. Replaying all library modules is a separate check.

Copyright (C) Dave Goel 2026–now. All rights reserved. See [LICENSE](../../LICENSE).
