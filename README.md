# Multiple Ergodic Averages Converge Pointwise After Averaging the Starting Point Along All but Two Commuting Maps

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-29)  
**Permanent record:** https://mathpreprints.org/XWNSG.KDTGB  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25738766  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25738765

## Abstract

Take commuting invertible probability-preserving transformations $`S_1,\ldots,S_k`$ and bounded functions $`f_1,\ldots,f_k`$, and let $`A_N(x)`$ be the average of the product $`f_1(S_1^n x)\cdots f_k(S_k^n x)`$ over $`1\le n\le N`$. These averages converge in $`L^2`$ by a theorem of Tao. We prove for every $`k\ge2`$ that they converge pointwise after averaging the starting point $`x`$ along any $`k-2`$ of the transformations: the spatial mean of the absolute error from the $`L^2`$ limit tends to zero almost everywhere. All spatial lengths and $`N`$ tend to infinity independently, and the error may be maximized separately at each starting point over lengths between $`N`$ and $`CN`$ for any fixed $`C\ge1`$. The proof builds on the recent pointwise theorem for two commuting transformations. More generally, for $`2\le r\le k`$, averaging along only $`k-r`$ of the transformations suffices for all systems if and only if pointwise convergence without spatial averaging holds for any choice of $`r`$ commuting transformations. We also extend the theorem to unbounded functions and find the sharp logarithmic threshold when a single input is integrable and the others are bounded.

## Contents

- `paper/multiple_ergodic_averages_v1.pdf`: the paper (v1, 7 pages).
- `paper/multiple_ergodic_averages_v1.tex`: its LaTeX source.
- `lean/`: Lean 4 formalization of all nine checked statements (see [`lean/README.md`](lean/README.md)).
- `SHA256SUMS`: checksums of the files.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_multiple_ergodic_averages/tree/main/lean

**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

All main theorems of version 1 of the paper (`Theorem 1.1`, `Lemma 2.1`, `Section 4.3`, and `Theorem 5.1`) are formally proved in Lean 4 across nine checked statements: three unconditional (`Spatial.lem_2_tail`, `Spatial.lem_2_fixed`, and `Spatial.thm_3_sharp`) and six conditional on explicit cited literature hypotheses entered as typed theorem parameters (`CubeInputs` packaging Host 2009 box seminorms/factors and Paik–Shmalo 2026 §10.1 root-dual disintegration, and `PairInput` packaging Guo–Xiao–Zhang 2026 Theorem 1.1 for bounded inputs in the pair case). No step of this paper's own deduction is assumed, no custom Lean axioms are introduced, and no computer check is assumed.

Lean 4 and nanoda checked the proofs, and `lake comparator` matched all nine theorems to their formal statements in `lean/Challenge.lean`. All proofs use only Lean's three standard axioms. See [the Lean README](lean/README.md), [the proof guide](lean/WHAT_TO_READ.md), and [the claim map](lean/CLAIM_MAP.tsv) for full details.

Theorem numbers as in version 1 of the paper. Numbering key: declaration names (`thm_1_*`, `lem_2_*`, `thm_3_*`) and inline `.lean` docstrings retain the un-sectioned labels (`Theorem 1` = Theorem 1.1, `Lemma 2` = Lemma 2.1, `Theorem 3` = Theorem 5.1).

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_multiple_ergodic_averages/

## License

- The paper (`paper/`) and our Lean 4 formalization (`lean/`): Copyright (C) Dave Goel 2026–now. All rights reserved. See [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE).
- Third-party dependencies (including Lean 4 and Mathlib) retain their own licenses.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_multiple_ergodic_averages/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_multiple_ergodic_averages/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-29 05:00:24 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982110** (`2026-12-29 05:32:07 UTC`)
- **`lean_v1`** — [`timestamps/lean_v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_multiple_ergodic_averages/blob/main/timestamps/lean_v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_multiple_ergodic_averages/blob/main/timestamps/lean_v1/SHA256SUMS.txt) (76 files: Lean 4 formalization) | RFC 3161 (DigiCert): `2026-12-29 06:26:30 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-29 06:26 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
