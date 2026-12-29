<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers, Lean 4 and nanoda. Statements compared with Comparator.**

All main theorems of the paper are proved given the cited results listed below. There are nine checked statements. Three have no cited hypotheses and six use them. There are zero custom Lean axioms.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | The kernel accepts the proofs with their stated hypotheses. | Passed |
| nanoda | An independent checker verified the exported library proofs. | Passed |
| Comparator | The types of the proved theorems match the stated comparison targets. | Passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_multiple_ergodic_averages/
<!-- LIVE-LINKS-END -->

Theorem numbers as in version 1 of the paper.

Numbering key: declaration names (`thm_1_*`, `lem_2_*`, `thm_3_*`) and inline `.lean` docstrings retain the un-sectioned labels (`Theorem 1` = Theorem 1.1, `Lemma 2` = Lemma 2.1, `Theorem 3` = Theorem 5.1).

# Multiple Ergodic Averages Converge Pointwise After Averaging the Starting Point Along All but Two Commuting Maps

[Paper (v1)](https://doi.org/10.5281/zenodo.25738766) · [All versions](https://doi.org/10.5281/zenodo.25738765) · [Repository](../README.md)

This comparison covers nine statements. Six use cited results. Both parts of Lemma 2.1 and the sharpness example have no external mathematical inputs.

## What is proved

**Theorem 1.1**, given `CubeInputs`, relates P(r), almost sure convergence for bounded measurable inputs on every system of r commuting probability-preserving automorphisms, to a statement for k such maps and bounded measurable inputs, with 2 ≤ r ≤ k. Select any k−r slots. At each starting point take the largest absolute difference from the L² limit over integer lengths from N through CN for fixed real C ≥ 1. Average that maximum over the selected directions. The average tends to zero almost surely as N and all spatial lengths grow independently. This assertion for all systems is equivalent to P(r). The additional hypothesis `PairInput` supplies P(2), giving the case of k−2 spatial slots.

**Lemma 2.1** proves that on a finite measure space adding an independent mean along a measure-preserving transformation preserves almost sure decay of a uniformly bounded nonnegative measurable family indexed by finitely many independent positive integer lengths. For a fixed bounded measurable real function the rectangular mean along measure-preserving maps converges almost surely and the limit preserves its integral.

**Section 4.3** keeps the bounded systems, fixed r, P(r) and box results of the forward direction. The band conclusion extends to positive integral-preserving linear contractions on real L∞, indexed by a countable directed set, with almost sure convergence on each fixed input and uniform asymptotic invariance on the unit ball for some positive power of each selected map. It also holds for rectangular means along commuting measure-preserving generators whose group contains these powers.

**Theorem 5.1** assumes `CubeInputs` and P(r) for the two convergence assertions. Sharpness uses neither. For the same systems, slots and band widths, measurable inputs have an L¹ limit with the same spatial conclusion if the exponents are at least one and their reciprocals sum to at most one. Put d equal to the number of spatial slots for a selected input and one more otherwise. For finite p the required moment integrates the p-th power of the modulus times the (d−1)-st power of one plus its positive logarithm, taken on the modulus. At infinity the input is pointwise bounded. Under strict inequality measurable inputs in ordinary Lᵖ suffice, including essential boundedness at infinity. For each d ≥ 2 and r ≥ 2 the power d−1 is sharp for one integrable input, with the others constant at one. The proof constructs examples both inside and outside the spatial set, even for C = 1.

## What is assumed

- `CubeInputs` supplies a nonnegative functional on each standard Borel probability space with Host’s norm bound, translation invariance and the box recurrence for real inputs bounded by one. With at least two other slots it gives a factor over which centered inputs have zero functional. It supplies a cube measure with diagonal and side symmetries, disintegration over the root and the density of the root dual span described by Paik and Shmalo. The span density and the invariant-weight representation are also argued in the paper.
- `PairInput` supplies the commuting pair theorem of Guo, Xiao and Zhang for bounded inputs. Only the pair case uses it.

These cited external inputs are not proved in this repository. They appear as explicit hypotheses. The [reading guide](WHAT_TO_READ.md) gives precise references and the construction from the stated inputs. The [claim map](CLAIM_MAP.tsv) identifies each declaration. For fixed 2 ≤ r ≤ k the forward implication assumes P(r) at that r only. The cited pair theorem supplies P(2). No general unaveraged three-map theorem is claimed.

## How to verify

Install Elan, Git, Bash, GNU coreutils and Python 3.11 or later. Run the following from this folder with the pinned Lean and Mathlib versions.

```sh
./scripts/check.sh
```

The expected final message is `Your solution is okay!` with exit status zero. [Challenge.lean](Challenge.lean) contains the comparison statements with intentional open bodies. [Solution.lean](Solution.lean) imports the complete proofs. The [comparison guide](comparator/README.md) explains the additional checks.

Copyright (C) Dave Goel 2026–now. All rights reserved in the Lean files and documentation. See [LICENSE](../LICENSE) and [NOTICE](../NOTICE).
